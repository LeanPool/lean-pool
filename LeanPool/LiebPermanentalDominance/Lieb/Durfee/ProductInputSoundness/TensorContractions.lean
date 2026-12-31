/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.Algebra
import Mathlib.Data.Fintype.CardEmbedding

/-! # Tensor contractions and shared Schmidt bounds -/

public section

open Equiv MonoidAlgebra Finset Matrix Polynomial
open Lieb Lieb.SWD Lieb.Durfee.HD7

namespace Lieb.Durfee

section MultiplicityOneAvg

open scoped ComplexOrder

/-- If `spechtAct ν z = 0` for all `ν : Nat.Partition N`, then `z = 0` in `ℂ[S_N]`. -/
private theorem eq_zero_of_spechtAct_eq_zero {N : ℕ} (z : MonoidAlgebra ℂ (Perm (Fin N)))
    (hz : ∀ ν : Nat.Partition N, spechtAct ν z = 0) : z = 0 := by
  rw [← algInner_self_eq_zero_iff, algInner_eq_coeff_one, coeff_one_eq_sum_trace_spechtAct]
  have h0 : ∀ ν : Nat.Partition N,
      LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (starAlg z * z)) = 0 := fun ν => by
    rw [spechtAct_mul, hz ν, LinearMap.comp_zero, map_zero]
  simp [h0]

/-- Tail symmetrizer on the last `N - a` indices of `Fin N` for `a ≤ N`. -/
@[expose] noncomputable def symIdemTail {a N : ℕ} (ha : a ≤ N) :
    MonoidAlgebra ℂ (Perm (Fin N)) :=
  (((N - a).factorial : ℂ)⁻¹) •
    ∑ τ : Perm (Fin (N - a)), single (blockPerm ha 1 τ) (1 : ℂ)

theorem starAlg_symIdemTail {a N : ℕ} (ha : a ≤ N) :
    starAlg (symIdemTail ha) = symIdemTail ha := by
  unfold symIdemTail
  rw [starAlg_smul, starAlg_sum, star_inv₀, star_natCast]
  congr 1
  have hinv : ∀ τ : Perm (Fin (N - a)), (blockPerm ha 1 τ)⁻¹ = blockPerm ha 1 τ⁻¹ := fun τ => by
    rw [← blockHom_apply ha (1, τ), ← blockHom_apply ha (1, τ⁻¹), ← map_inv]; simp
  simp_rw [starAlg_single, star_one, hinv]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl

private theorem single_blockPerm_right_mul_symIdemTail {a N : ℕ} (ha : a ≤ N)
    (τ₀ : Perm (Fin (N - a))) :
    single (blockPerm ha 1 τ₀) (1 : ℂ) * symIdemTail ha = symIdemTail ha := by
  unfold symIdemTail
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  have hmul : ∀ τ : Perm (Fin (N - a)),
      blockPerm ha 1 τ₀ * blockPerm ha 1 τ = blockPerm ha 1 (τ₀ * τ) := fun τ => by
    rw [← blockHom_apply ha (1, τ₀), ← blockHom_apply ha (1, τ), ← map_mul, blockHom_apply]; simp
  simp_rw [MonoidAlgebra.single_mul_single, one_mul, hmul]
  exact Fintype.sum_equiv (Equiv.mulLeft τ₀) _ _ fun _ => rfl

theorem symIdemTail_mul_self {a N : ℕ} (ha : a ≤ N) :
    symIdemTail ha * symIdemTail ha = symIdemTail ha := by
  conv_lhs => lhs; unfold symIdemTail
  rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [single_blockPerm_right_mul_symIdemTail ha]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]

theorem symIdemTail_mul_comm_blockLeftAlg {a N : ℕ} (ha : a ≤ N)
    (x : MonoidAlgebra ℂ (Perm (Fin a))) :
    symIdemTail ha * blockLeftAlg ha x = blockLeftAlg ha x * symIdemTail ha := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, mul_add, add_mul, h₁, h₂]
  | single σ c =>
    unfold symIdemTail
    rw [blockLeftAlg_single, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    congr 1
    rw [← blockHom_apply ha (1, τ), ← blockHom_apply ha (σ, 1), ← map_mul, ← map_mul]
    simp

private theorem blockPerm_right_of_le {m a N : ℕ} (hma : m ≤ a) (haN : a ≤ N)
    (τ : Perm (Fin (N - a))) :
    ∃ τ' : Perm (Fin (N - m)), blockPerm haN 1 τ = blockPerm (hma.trans haN) 1 τ' := by
  have hfix : ∀ i : Fin m, blockPerm haN 1 τ (Fin.castLE (hma.trans haN) i) =
      Fin.castLE (hma.trans haN) i := fun i => by
    have h1 : Fin.castLE (hma.trans haN) i = blockEquiv haN (Sum.inl (Fin.castLE hma i)) := by
      ext; simp [blockEquiv]
    rw [h1, blockPerm, Equiv.permCongr_apply]; simp
  let e : Fin (N - m) ≃ {x : Fin N // m ≤ (x : ℕ)} :=
    { toFun := fun j => ⟨blockEquiv (hma.trans haN) (Sum.inr j), by simp [blockEquiv]⟩
      invFun := fun x => ⟨x.val.val - m, by omega⟩
      left_inv := fun j => Fin.ext (by simp [blockEquiv])
      right_inv := fun x => Subtype.ext (Fin.ext (by simp [blockEquiv]; omega)) }
  have hmem : ∀ j : Fin (N - m), m ≤ (blockPerm haN 1 τ (e j).val : ℕ) := by
    intro j
    by_contra hlt
    have h1 : blockPerm haN 1 τ (e j).val = Fin.castLE (hma.trans haN) ⟨(blockPerm haN 1 τ
      (e j).val).val, by omega⟩ :=
      Fin.ext rfl
    have h2 := hfix ⟨(blockPerm haN 1 τ (e j).val).val, by omega⟩
    have hinj := (blockPerm haN 1 τ).injective (h1.trans h2.symm)
    have hge := (e j).property
    have := congrArg Fin.val hinj
    simp at this; omega
  let τ' : Perm (Fin (N - m)) :=
    Equiv.ofBijective (fun j => e.symm ⟨blockPerm haN 1 τ (e j).val, hmem j⟩) <|
      (Finite.injective_iff_bijective).1 fun j₁ j₂ h => by
        have h1 := congrArg Subtype.val (e.symm.injective h)
        exact e.injective (Subtype.ext ((blockPerm haN 1 τ).injective h1))
  refine ⟨τ', ?_⟩
  ext x
  by_cases hxm : (x : ℕ) < m
  · have hx' : x = Fin.castLE (hma.trans haN) ⟨x.val, hxm⟩ := Fin.ext rfl
    have hx'' : x = blockEquiv (hma.trans haN) (Sum.inl ⟨x.val, hxm⟩) := by ext; simp [blockEquiv]
    have hL : blockPerm haN 1 τ x = x := by rw [hx', hfix ⟨x.val, hxm⟩]
    have hR : blockPerm (hma.trans haN) 1 τ' x = x := by
      conv_lhs => rw [hx'']
      rw [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      simpa using hx''.symm
    rw [hL, hR]
  · have hxe : x = (e ⟨x.val - m, by omega⟩).val := Fin.ext (by simp [e, blockEquiv]; omega)
    have hxb : x = blockEquiv (hma.trans haN) (Sum.inr ⟨x.val - m, by omega⟩) := hxe
    conv_rhs => rw [hxb, blockPerm, Equiv.permCongr_apply]
    simp only [Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inr]
    have hτ' : blockEquiv (hma.trans haN) (Sum.inr (τ' ⟨x.val - m, by omega⟩)) =
        (e (τ' ⟨x.val - m, by omega⟩)).val := rfl
    rw [hτ']
    simp only [τ', Equiv.ofBijective_apply, Equiv.apply_symm_apply]
    rw [← hxe]

private theorem symIdemTail_mul_of_le_left {m a N : ℕ} (hma : m ≤ a) (haN : a ≤ N) :
    symIdemTail haN * symIdemTail (hma.trans haN) = symIdemTail (hma.trans haN) := by
  conv_lhs => lhs; unfold symIdemTail
  rw [smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ τ : Perm (Fin (N - a)),
      single (blockPerm haN 1 τ) (1 : ℂ) * symIdemTail (hma.trans haN) =
        symIdemTail (hma.trans haN) := fun τ => by
    obtain ⟨τ', hτ'⟩ := blockPerm_right_of_le hma haN τ
    rw [hτ', single_blockPerm_right_mul_symIdemTail]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]

private theorem symIdemTail_mul_of_le_right {m a N : ℕ} (hma : m ≤ a) (haN : a ≤ N) :
    symIdemTail (hma.trans haN) * symIdemTail haN = symIdemTail (hma.trans haN) := by
  have h := congrArg starAlg (symIdemTail_mul_of_le_left hma haN)
  rwa [starAlg_mul, starAlg_symIdemTail, starAlg_symIdemTail] at h

private theorem symIdemTail_add_eq_symIdemRight (a b : ℕ) :
    symIdemTail (Nat.le_add_right a b) = symIdemRight a b := by
  unfold symIdemTail
  rw [symIdemRight_eq]
  have hsub : a + b - a = b := Nat.add_sub_cancel_left a b
  let e : Perm (Fin (a + b - a)) ≃ Perm (Fin b) := (finCongr hsub).permCongr
  rw [show (((a + b - a).factorial : ℂ)⁻¹) = ((b.factorial : ℂ)⁻¹) by rw [hsub]]
  congr 1
  refine Fintype.sum_equiv e _ _ fun τ => ?_
  congr 1
  ext x
  by_cases hxa : (x : ℕ) < a
  · have hx1 : x = blockEquiv (Nat.le_add_right a b) (Sum.inl ⟨x.val, hxa⟩) :=
      by ext; simp [blockEquiv]
    have hx2 : x = Fin.castAdd b ⟨x.val, hxa⟩ := Fin.ext rfl
    have hL : blockPerm (Nat.le_add_right a b) 1 τ x = x := by
      conv_lhs => rw [hx1]
      rw [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      simpa using hx1.symm
    have hR : lrPerm (1 : Perm (Fin a)) (e τ) x = x := by
      conv_lhs => rw [hx2]
      rw [lrPerm_castAdd]
      exact hx2.symm
    rw [hL, hR]
  · have hx1 : x = blockEquiv (Nat.le_add_right a b) (Sum.inr ⟨x.val - a, by omega⟩) := by
      ext; simp [blockEquiv]; omega
    have hx2 : x = Fin.natAdd a ⟨x.val - a, by omega⟩ := Fin.ext (by simp; omega)
    have hL : blockPerm (Nat.le_add_right a b) 1 τ x =
        blockEquiv (Nat.le_add_right a b) (Sum.inr (τ ⟨x.val - a, by omega⟩)) := by
      conv_lhs => rw [hx1]
      rw [blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rfl
    have hR : lrPerm (1 : Perm (Fin a)) (e τ) x = Fin.natAdd a (e τ ⟨x.val - a, by omega⟩) := by
      conv_lhs => rw [hx2]
      exact lrPerm_natAdd 1 (e τ) ⟨x.val - a, by omega⟩
    rw [hL, hR]
    simp [blockEquiv, e, Equiv.permCongr_apply]

open Classical in
theorem trace_blockLeftAlg_centralIdempotent_mul_symIdemTail {a N : ℕ} (ha : a ≤ N)
    (μ : Nat.Partition a) (α : Nat.Partition N) :
    LinearMap.trace ℂ (spechtSpace α)
      (spechtAct α (blockLeftAlg ha (centralIdempotent μ) * symIdemTail ha)) =
      if IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition α) then
        spechtChar μ 1 else 0 := by
  have hgen : ∀ {a b N : ℕ} (h : a + b = N) (μ : Nat.Partition a) (α : Nat.Partition N),
      LinearMap.trace ℂ (spechtSpace α)
        (spechtAct α (blockLeftAlg (show a ≤ N by omega) (centralIdempotent μ) *
          symIdemTail (show a ≤ N by omega))) =
        if IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition α) then
          spechtChar μ 1 else 0 := by
    intro a b N h; subst h; intro μ α
    rw [symIdemTail_add_eq_symIdemRight]
    exact trace_centralIdempotent_mul_symIdemRight μ b α
  exact hgen (Nat.add_sub_cancel' ha) μ α

/-- `S_a`-conjugation average on the first `a` coordinates inside `ℂ[S_N]`. -/
private noncomputable def avgBlockLeft {a N : ℕ} (ha : a ≤ N)
    (x : MonoidAlgebra ℂ (Perm (Fin N))) : MonoidAlgebra ℂ (Perm (Fin N)) :=
  ((a.factorial : ℂ)⁻¹) • ∑ σ : Perm (Fin a),
    MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) * x *
      MonoidAlgebra.single (blockPerm ha σ⁻¹ 1) (1 : ℂ)

private theorem avgBlockLeft_comm {a N : ℕ} (ha : a ≤ N) (x : MonoidAlgebra ℂ (Perm (Fin N)))
    (ρ : Perm (Fin a)) :
    MonoidAlgebra.single (blockPerm ha ρ 1) (1 : ℂ) * avgBlockLeft ha x =
      avgBlockLeft ha x * MonoidAlgebra.single (blockPerm ha ρ 1) (1 : ℂ) := by
  unfold avgBlockLeft
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  have hmul : ∀ σ₁ σ₂ : Perm (Fin a),
      blockPerm ha σ₁ 1 * blockPerm ha σ₂ 1 = blockPerm ha (σ₁ * σ₂) 1 := fun σ₁ σ₂ => by
    rw [← blockHom_apply ha (σ₁, 1), ← blockHom_apply ha (σ₂, 1), ← map_mul, blockHom_apply]; simp
  refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun σ => ?_
  change MonoidAlgebra.single (blockPerm ha ρ 1) (1 : ℂ) *
      (MonoidAlgebra.single (blockPerm ha σ 1) 1 * x * MonoidAlgebra.single
        (blockPerm ha σ⁻¹ 1) 1) =
    MonoidAlgebra.single (blockPerm ha (ρ * σ) 1) 1 * x *
      MonoidAlgebra.single (blockPerm ha (ρ * σ)⁻¹ 1) 1 * MonoidAlgebra.single (blockPerm ha ρ 1) 1
  rw [← mul_assoc (MonoidAlgebra.single (blockPerm ha ρ 1) 1),
    ← mul_assoc (MonoidAlgebra.single (blockPerm ha ρ 1) 1),
    MonoidAlgebra.single_mul_single, one_mul, hmul,
    mul_assoc (MonoidAlgebra.single (blockPerm ha (ρ * σ) 1) 1 * x),
    MonoidAlgebra.single_mul_single, one_mul, hmul, _root_.mul_inv_rev,
    mul_assoc σ⁻¹ ρ⁻¹ ρ, inv_mul_cancel, mul_one, mul_assoc]

private theorem avgBlockLeft_mul_left_comm {a N : ℕ} (ha : a ≤ N)
    (y x : MonoidAlgebra ℂ (Perm (Fin N)))
    (hy : ∀ σ : Perm (Fin a), MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) * y =
      y * MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ)) :
    avgBlockLeft ha (y * x) = y * avgBlockLeft ha x := by
  unfold avgBlockLeft
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_assoc (MonoidAlgebra.single (blockPerm ha σ 1) 1) y x, hy σ,
    mul_assoc y (MonoidAlgebra.single (blockPerm ha σ 1) 1) x,
    mul_assoc y (MonoidAlgebra.single (blockPerm ha σ 1) 1 * x)]

private theorem avgBlockLeft_mul_right_comm {a N : ℕ} (ha : a ≤ N)
    (x y : MonoidAlgebra ℂ (Perm (Fin N)))
    (hy : ∀ σ : Perm (Fin a), MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) * y =
      y * MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ)) :
    avgBlockLeft ha (x * y) = avgBlockLeft ha x * y := by
  unfold avgBlockLeft
  rw [smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_assoc (MonoidAlgebra.single (blockPerm ha σ 1) 1) x y,
    mul_assoc (MonoidAlgebra.single (blockPerm ha σ 1) 1 * x) y,
    ← hy σ⁻¹, ← mul_assoc (MonoidAlgebra.single (blockPerm ha σ 1) 1 * x)]

theorem spechtAct_smul {N : ℕ} (α : Nat.Partition N) (c : ℂ)
    (x : MonoidAlgebra ℂ (Perm (Fin N))) : spechtAct α (c • x) = c • spechtAct α x :=
  LinearMap.ext fun v => Subtype.ext (smul_mul_assoc c x v.val)

private theorem spechtAct_sub {N : ℕ} (α : Nat.Partition N)
    (x y : MonoidAlgebra ℂ (Perm (Fin N))) : spechtAct α (x - y) = spechtAct α x - spechtAct α y :=
  LinearMap.ext fun v => Subtype.ext (sub_mul x y v.val)

theorem spechtAct_sum {N : ℕ} {ι : Type*} (α : Nat.Partition N) (s : Finset ι)
    (f : ι → MonoidAlgebra ℂ (Perm (Fin N))) :
    spechtAct α (∑ i ∈ s, f i) = ∑ i ∈ s, spechtAct α (f i) :=
  LinearMap.ext fun v => Subtype.ext (by
    change (∑ i ∈ s, f i) * v.val = ((∑ i ∈ s, spechtAct α (f i)) v).val
    rw [Finset.sum_mul, LinearMap.sum_apply, Submodule.coe_sum]
    rfl)

private theorem trace_spechtAct_avgBlockLeft {a N : ℕ} (ha : a ≤ N) (α : Nat.Partition N)
    (x : MonoidAlgebra ℂ (Perm (Fin N))) :
    LinearMap.trace ℂ (spechtSpace α) (spechtAct α (avgBlockLeft ha x)) =
      LinearMap.trace ℂ (spechtSpace α) (spechtAct α x) := by
  unfold avgBlockLeft
  rw [spechtAct_smul, map_smul, spechtAct_sum, map_sum]
  have hterm : ∀ σ : Perm (Fin a),
      LinearMap.trace ℂ (spechtSpace α)
        (spechtAct α (MonoidAlgebra.single (blockPerm ha σ 1) 1 * x *
          MonoidAlgebra.single (blockPerm ha σ⁻¹ 1) 1)) =
      LinearMap.trace ℂ (spechtSpace α) (spechtAct α x) := fun σ => by
    rw [spechtAct_mul, LinearMap.trace_comp_comm', ← spechtAct_mul, ← mul_assoc,
      MonoidAlgebra.single_mul_single, one_mul, ← blockHom_apply ha (σ⁻¹, 1),
      ← blockHom_apply ha (σ, 1), ← map_mul, Prod.mk_mul_mk, inv_mul_cancel, one_mul,
      show (1, 1) = (1 : Perm (Fin a) × Perm (Fin (N - a))) from rfl, map_one,
      ← MonoidAlgebra.one_def, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]

private theorem avgBlockLeft_youngIdempotent {a N : ℕ} (ha : a ≤ N) (μ : Nat.Partition a) :
    avgBlockLeft ha (blockLeftAlg ha ((youngKappa μ)⁻¹ • youngSymmetrizer μ)) =
      (spechtChar μ 1)⁻¹ • blockLeftAlg ha (centralIdempotent μ) := by
  unfold avgBlockLeft
  have hsum : ∑ σ : Perm (Fin a),
      MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) *
        blockLeftAlg ha ((youngKappa μ)⁻¹ • youngSymmetrizer μ) *
        MonoidAlgebra.single (blockPerm ha σ⁻¹ 1) (1 : ℂ) =
      (youngKappa μ)⁻¹ • blockLeftAlg ha
        (∑ σ : Perm (Fin a), MonoidAlgebra.single σ (1 : ℂ) * youngSymmetrizer μ *
          MonoidAlgebra.single σ⁻¹ 1) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_mul, blockLeftAlg_single, blockLeftAlg_single, map_smul, mul_smul_comm,
      smul_mul_assoc]
  rw [hsum, smul_smul]
  have hcen := congrArg (blockLeftAlg ha) (centralIdempotent_eq_sum_conj μ)
  rw [map_smul] at hcen
  have hκ := youngKappa_eq μ
  have ha_ne : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
  have hf_ne : spechtChar μ 1 ≠ 0 := spechtChar_one_ne_zero' μ
  rw [hcen, smul_smul]
  congr 1
  rw [hκ]
  field_simp

/-- Trace of an idempotent linear endomorphism equals the dimension of its range. -/
private theorem finrank_range_eq_trace_of_idempotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (P : V →ₗ[ℂ] V) (hP : P.comp P = P) :
    (Module.finrank ℂ (LinearMap.range P) : ℂ) = LinearMap.trace ℂ V P := by
  have hfac : P = (LinearMap.range P).subtype.comp P.rangeRestrict := by
    ext v; rfl
  have hid : P.rangeRestrict.comp (LinearMap.range P).subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨v, ⟨w, rfl⟩⟩
    exact Subtype.ext (LinearMap.congr_fun hP w)
  conv_rhs => rw [hfac]
  rw [LinearMap.trace_comp_comm', hid, LinearMap.trace_id]

theorem mul_three_mul_three {A : Type*} [Semigroup A] (a₁ a₂ b₁ b₂ c₁ c₂ : A)
    (h1 : b₁ * a₂ = a₂ * b₁) (h2 : c₁ * a₂ = a₂ * c₁) (h3 : c₁ * b₂ = b₂ * c₁) :
    (a₁ * b₁ * c₁) * (a₂ * b₂ * c₂) = (a₁ * a₂) * (b₁ * b₂) * (c₁ * c₂) := by
  calc (a₁ * b₁ * c₁) * (a₂ * b₂ * c₂)
      = a₁ * b₁ * ((c₁ * a₂) * b₂ * c₂) := by simp only [mul_assoc]
    _ = a₁ * (b₁ * a₂) * ((c₁ * b₂) * c₂) := by rw [h2]; simp only [mul_assoc]
    _ = (a₁ * a₂) * (b₁ * b₂) * (c₁ * c₂) := by rw [h1, h3]; simp only [mul_assoc]

/-- **Multiplicity-one `S_a`-averaging lemma in `ℂ[S_N]`**:
if `IsHorizStripOver μ α` (`|μ| = a`, `|α| = N`), `F = e_μ * e_α * symIdemTail ha`,
and `X ∈ ℂ[S_N]` satisfies `F * X = X`, `X * F = X`, and commutes with `S_a` on the left block,
then `X = (Tr_{V^α}(X) / f^μ) • F`. -/
theorem multiplicity_one_avgBlockLeft {a N : ℕ} (ha : a ≤ N)
    (μ : Nat.Partition a) (α : Nat.Partition N)
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition α))
    (X : MonoidAlgebra ℂ (Perm (Fin N)))
    (hFX : (blockLeftAlg ha (centralIdempotent μ) * centralIdempotent α * symIdemTail ha) * X = X)
    (hXF : X * (blockLeftAlg ha (centralIdempotent μ) * centralIdempotent α * symIdemTail ha) = X)
    (hcomm : ∀ σ : Perm (Fin a),
      MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) * X =
        X * MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ)) :
    X = (LinearMap.trace ℂ (spechtSpace α) (spechtAct α X) / spechtChar μ 1) •
      (blockLeftAlg ha (centralIdempotent μ) * centralIdempotent α * symIdemTail ha) := by
  set F := blockLeftAlg ha (centralIdempotent μ) * centralIdempotent α * symIdemTail ha
  set yμ : MonoidAlgebra ℂ (Perm (Fin a)) := (youngKappa μ)⁻¹ • youngSymmetrizer μ
  set Y := blockLeftAlg ha yμ * centralIdempotent α * symIdemTail ha
  have hyμ_idem : yμ * yμ = yμ := by
    simp only [yμ, smul_mul_smul_comm, youngSymmetrizer_mul_self_eq_kappa, smul_smul]
    rw [mul_assoc, inv_mul_cancel₀ (youngKappa_ne_zero μ), mul_one]
  have hY_idem : Y * Y = Y := by
    simp only [Y]
    rw [mul_three_mul_three _ _ _ _ _ _ (centralIdempotent_mul_comm α _).symm
      (symIdemTail_mul_comm_blockLeftAlg ha _) (centralIdempotent_mul_comm α _),
      ← map_mul, hyμ_idem, centralIdempotent_mul_self, symIdemTail_mul_self]
  have havgY : avgBlockLeft ha Y = (spechtChar μ 1)⁻¹ • F := by
    have hcomm_α : ∀ σ : Perm (Fin a),
        MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) * (centralIdempotent α * symIdemTail ha) =
        (centralIdempotent α * symIdemTail ha) *
          MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) := fun σ => by
      have hs : MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) =
          blockLeftAlg ha (MonoidAlgebra.single σ 1) :=
        (blockLeftAlg_single ha σ 1).symm
      rw [← mul_assoc, centralIdempotent_mul_comm α _, mul_assoc, hs,
        ← symIdemTail_mul_comm_blockLeftAlg ha (MonoidAlgebra.single σ 1), ← mul_assoc]
    have hY_re : Y = blockLeftAlg ha yμ * (centralIdempotent α * symIdemTail ha) := by
      simp only [Y, mul_assoc]
    rw [hY_re, avgBlockLeft_mul_right_comm ha _ _ hcomm_α, avgBlockLeft_youngIdempotent ha μ,
      smul_mul_assoc]
    simp only [F, mul_assoc]
  have htrF : LinearMap.trace ℂ (spechtSpace α) (spechtAct α F) = spechtChar μ 1 := by
    have hF_re : F = (blockLeftAlg ha (centralIdempotent μ) * symIdemTail ha) *
      centralIdempotent α := by
      simp only [F, mul_assoc, ← centralIdempotent_mul_comm]
    rw [hF_re, spechtAct_mul, spechtAct_centralIdempotent, ite_eq_left rfl, one_smul,
      LinearMap.comp_id, trace_blockLeftAlg_centralIdempotent_mul_symIdemTail ha μ α,
      ite_eq_left hhor]
  have htrY : LinearMap.trace ℂ (spechtSpace α) (spechtAct α Y) = 1 := by
    rw [← trace_spechtAct_avgBlockLeft ha α Y, havgY, spechtAct_smul, map_smul, htrF,
      smul_eq_mul, inv_mul_cancel₀ (spechtChar_one_ne_zero' μ)]
  have hP_idem : (spechtAct α Y).comp (spechtAct α Y) = spechtAct α Y := by
    rw [← spechtAct_mul, hY_idem]
  have hdim1 : Module.finrank ℂ (LinearMap.range (spechtAct α Y)) = 1 := by
    have h := finrank_range_eq_trace_of_idempotent (spechtAct α Y) hP_idem
    rw [htrY] at h
    exact Nat.cast_injective (R := ℂ) (by simpa using h)
  -- `X` commutes with `Y` because `X` commutes with `blockLeftAlg ha yμ`, `e_α`, and
  -- `symIdemTail ha`
  have hX_comm_blk : ∀ z : MonoidAlgebra ℂ (Perm (Fin a)), blockLeftAlg ha z * X = X *
    blockLeftAlg ha z := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha' hb' => rw [map_add, add_mul, mul_add, ha', hb']
    | single σ c =>
      rw [blockLeftAlg_single,
        show MonoidAlgebra.single (blockPerm ha σ 1) c =
          c • MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
        smul_mul_assoc, mul_smul_comm, hcomm σ]
  have hX_comm_sym : symIdemTail ha * X = X * symIdemTail ha := by
    have hFL : symIdemTail ha * F = F := by
      simp only [F]
      rw [← mul_assoc, ← mul_assoc, symIdemTail_mul_comm_blockLeftAlg,
        mul_assoc (blockLeftAlg ha (centralIdempotent μ)),
        centralIdempotent_mul_comm α (symIdemTail ha),
        ← mul_assoc (blockLeftAlg ha (centralIdempotent μ)),
        mul_assoc (blockLeftAlg ha (centralIdempotent μ) * centralIdempotent α),
        symIdemTail_mul_self]
    have hFR : F * symIdemTail ha = F := by simp only [F, mul_assoc, symIdemTail_mul_self]
    calc symIdemTail ha * X = symIdemTail ha * (F * X) := by rw [hFX]
      _ = (symIdemTail ha * F) * X := (mul_assoc _ _ _).symm
      _ = F * X := by rw [hFL]
      _ = X := hFX
      _ = X * F := hXF.symm
      _ = X * (F * symIdemTail ha) := by rw [hFR]
      _ = (X * F) * symIdemTail ha := (mul_assoc _ _ _).symm
      _ = X * symIdemTail ha := by rw [hXF]
  have hXY_comm : Y * X = X * Y := by
    simp only [Y]
    calc blockLeftAlg ha yμ * centralIdempotent α * symIdemTail ha * X
        = blockLeftAlg ha yμ * centralIdempotent α * (X * symIdemTail ha) := by
          rw [mul_assoc, hX_comm_sym]
      _ = blockLeftAlg ha yμ * (X * centralIdempotent α) * symIdemTail ha := by
          rw [← mul_assoc (blockLeftAlg ha yμ * centralIdempotent α),
            mul_assoc (blockLeftAlg ha yμ), ← centralIdempotent_mul_comm α X, ← mul_assoc]
      _ = X * (blockLeftAlg ha yμ * centralIdempotent α * symIdemTail ha) := by
          rw [← mul_assoc (blockLeftAlg ha yμ), hX_comm_blk yμ, mul_assoc, mul_assoc,
            ← mul_assoc (blockLeftAlg ha yμ)]
  -- On the 1-dimensional space `range (spechtAct α Y)`, `spechtAct α X` acts by a scalar `c`
  have hY_ne : spechtAct α Y ≠ 0 := by
    intro h0; rw [h0, map_zero] at htrY; exact zero_ne_one htrY
  obtain ⟨w0, hw0⟩ : ∃ w0 : spechtSpace α, spechtAct α Y w0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hY_ne (LinearMap.ext hall)
  let v0 : LinearMap.range (spechtAct α Y) := ⟨spechtAct α Y w0, ⟨w0, rfl⟩⟩
  have hv0 : v0 ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  have hv0_span : ∀ w : LinearMap.range (spechtAct α Y), ∃ c : ℂ, c • v0 = w :=
    (finrank_eq_one_iff_of_ne_zero' v0 hv0).1 hdim1
  have hXv0_mem : spechtAct α X v0.val ∈ LinearMap.range (spechtAct α Y) := by
    obtain ⟨w, hw⟩ := v0.property
    refine ⟨spechtAct α X w, ?_⟩
    rw [← hw, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← spechtAct_mul, ← spechtAct_mul,
      hXY_comm]
  obtain ⟨c, hc⟩ := hv0_span ⟨spechtAct α X v0.val, hXv0_mem⟩
  have hXY_eq : spechtAct α ((X - c • F) * Y) = 0 := by
    ext w
    simp only [LinearMap.zero_apply, spechtAct_mul, LinearMap.comp_apply]
    obtain ⟨a0, ha0⟩ := hv0_span ⟨spechtAct α Y w, ⟨w, rfl⟩⟩
    have hYw : spechtAct α Y w = a0 • v0.val := (congrArg Subtype.val ha0).symm
    have hF_v0 : spechtAct α F v0.val = v0.val := by
      have hFY : F * Y = Y := by
        have hcy : centralIdempotent μ * yμ = yμ := by
          have : centralIdempotent μ * youngSymmetrizer μ = youngSymmetrizer μ := by
            have := centralIdempotent_mul_apply μ μ ⟨youngSymmetrizer μ, ⟨1, by simp⟩⟩
            simpa using this
          simp only [yμ, mul_smul_comm, this]
        simp only [F, Y]
        rw [mul_three_mul_three _ _ _ _ _ _ (centralIdempotent_mul_comm α _).symm
          (symIdemTail_mul_comm_blockLeftAlg ha _) (centralIdempotent_mul_comm α _),
          ← map_mul, hcy, centralIdempotent_mul_self, symIdemTail_mul_self]
      obtain ⟨w0, hw0⟩ := v0.property
      rw [← hw0, ← LinearMap.comp_apply, ← spechtAct_mul, hFY]
    have hXv0 : spechtAct α X v0.val = c • v0.val := congrArg Subtype.val hc.symm
    rw [hYw, spechtAct_sub, spechtAct_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_smul,
      map_smul, hXv0, hF_v0, smul_comm, sub_self]
  have hXcF_α : spechtAct α (X - c • F) = 0 := by
    have hcomm_sub : ∀ σ : Perm (Fin a),
        MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) * (X - c • F) =
          (X - c • F) * MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) := fun σ => by
      have hcommF : MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) * F =
          F * MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) := by
        have hs : MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) =
            blockLeftAlg ha (MonoidAlgebra.single σ 1) :=
          (blockLeftAlg_single ha σ 1).symm
        simp only [F]
        calc MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) *
              (blockLeftAlg ha (centralIdempotent μ) * centralIdempotent α * symIdemTail ha)
            = blockLeftAlg ha (MonoidAlgebra.single σ 1 * centralIdempotent μ) *
              centralIdempotent α * symIdemTail ha := by
                rw [hs, ← mul_assoc, ← mul_assoc, ← map_mul]
          _ = blockLeftAlg ha (centralIdempotent μ * MonoidAlgebra.single σ 1) *
              centralIdempotent α * symIdemTail ha := by
                rw [centralIdempotent_mul_comm μ]
          _ = blockLeftAlg ha (centralIdempotent μ) *
              (blockLeftAlg ha (MonoidAlgebra.single σ 1) * centralIdempotent α) *
                symIdemTail ha := by
                rw [map_mul, mul_assoc (blockLeftAlg ha (centralIdempotent μ))]
          _ = blockLeftAlg ha (centralIdempotent μ) * centralIdempotent α *
              (blockLeftAlg ha (MonoidAlgebra.single σ 1) * symIdemTail ha) := by
                rw [centralIdempotent_mul_comm α _, ← mul_assoc (blockLeftAlg ha
                  (centralIdempotent μ)),
                  mul_assoc (blockLeftAlg ha (centralIdempotent μ) * centralIdempotent α)]
          _ = blockLeftAlg ha (centralIdempotent μ) * centralIdempotent α * symIdemTail ha *
              MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) := by
                rw [← symIdemTail_mul_comm_blockLeftAlg ha (MonoidAlgebra.single σ 1),
                  ← mul_assoc, ← hs]
      rw [mul_sub, sub_mul, hcomm σ, mul_smul_comm, smul_mul_assoc, hcommF]
    have havg_zero : spechtAct α (avgBlockLeft ha ((X - c • F) * Y)) = 0 := by
      unfold avgBlockLeft
      rw [spechtAct_smul, spechtAct_sum]
      have hterm : ∀ σ : Perm (Fin a),
          spechtAct α (MonoidAlgebra.single (blockPerm ha σ 1) 1 * ((X - c • F) * Y) *
            MonoidAlgebra.single (blockPerm ha σ⁻¹ 1) 1) = 0 :=
        fun σ => by
          rw [spechtAct_mul, spechtAct_mul, hXY_eq, LinearMap.comp_zero, LinearMap.zero_comp]
      simp [hterm]
    rw [avgBlockLeft_mul_left_comm ha (X - c • F) Y hcomm_sub, havgY, mul_smul_comm,
      spechtAct_smul] at havg_zero
    have hXF_sub : (X - c • F) * F = X - c • F := by
      have hFF : F * F = F := by
        simp only [F]
        rw [mul_three_mul_three _ _ _ _ _ _ (centralIdempotent_mul_comm α _).symm
          (symIdemTail_mul_comm_blockLeftAlg ha _) (centralIdempotent_mul_comm α _),
          ← map_mul, centralIdempotent_mul_self, centralIdempotent_mul_self, symIdemTail_mul_self]
      rw [sub_mul, hXF, smul_mul_assoc, hFF]
    rw [hXF_sub] at havg_zero
    exact (smul_eq_zero.1 havg_zero).resolve_left (inv_ne_zero (spechtChar_one_ne_zero' μ))
  have hXcF_all : X - c • F = 0 := by
    refine eq_zero_of_spechtAct_eq_zero (X - c • F) fun ν => ?_
    by_cases hν : ν = α
    · subst hν; exact hXcF_α
    · have hFν : spechtAct ν F = 0 := by
        have hF_re : F = (blockLeftAlg ha (centralIdempotent μ) * symIdemTail ha) *
          centralIdempotent α := by
          simp only [F, mul_assoc, ← centralIdempotent_mul_comm]
        rw [hF_re, spechtAct_mul, spechtAct_centralIdempotent, ite_eq_right (Ne.symm hν), zero_smul,
          LinearMap.comp_zero]
      have hXν : spechtAct ν X = 0 := by rw [← hFX, spechtAct_mul, hFν, LinearMap.zero_comp]
      rw [spechtAct_sub, spechtAct_smul, hXν, hFν, smul_zero]
      exact LinearMap.ext fun _ => by simp
  have hXeq : X = c • F := sub_eq_zero.1 hXcF_all
  have hc_val : c = LinearMap.trace ℂ (spechtSpace α) (spechtAct α X) / spechtChar μ 1 := by
    have htrX := congrArg (fun z => LinearMap.trace ℂ (spechtSpace α) (spechtAct α z)) hXeq
    rw [spechtAct_smul, map_smul, htrF, smul_eq_mul] at htrX
    rw [htrX, mul_div_cancel_right₀ _ (spechtChar_one_ne_zero' μ)]
  rw [← hc_val]; exact hXeq

/-- Tail-parameterized version of `pieri_slice_alg_id` for `m ≤ a ≤ N`. -/
theorem pieri_slice_alg_id_tail {m a N : ℕ} (hma : m ≤ a) (haN : a ≤ N)
    (β : Nat.Partition m) (μ : Nat.Partition a) (α : Nat.Partition N)
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
    (hβμ : YoungDiagram.ofPartition β ≤ YoungDiagram.ofPartition μ)
    (hμα : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition α) :
    let P := blockLeftAlg (hma.trans haN) (centralIdempotent β) * centralIdempotent α *
      symIdemTail (hma.trans haN)
    P * blockLeftAlg haN (centralIdempotent μ) * P =
      ((sliceWeight ((YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition μ).cells)
          ((YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition β).cells) /
          (((N - m).choose (N - a) : ℕ) : ℚ) : ℚ) : ℂ) • P := by
  have hgen : ∀ {m p k N a : ℕ} (hN : m + p = N) (ha : m + p - k = a) (hk : k ≤ p)
      (β : Nat.Partition m) (μ : Nat.Partition a) (α : Nat.Partition N)
      (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
      (hβμ : YoungDiagram.ofPartition β ≤ YoungDiagram.ofPartition μ)
      (hμα : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition α),
      let P := blockLeftAlg (show m ≤ N by omega) (centralIdempotent β) * centralIdempotent α *
        symIdemTail (show m ≤ N by omega)
      P * blockLeftAlg (show a ≤ N by omega) (centralIdempotent μ) * P =
        ((sliceWeight ((YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition μ).cells)
            ((YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition β).cells) /
            (((N - m).choose (N - a) : ℕ) : ℚ) : ℚ) : ℂ) • P := by
    intro m p k N a hN ha hk
    subst hN; subst ha
    intro β μ α hhor hβμ hμα
    have hsub1 : m + p - m = p := Nat.add_sub_cancel_left m p
    have hsub2 : m + p - (m + p - k) = k := by omega
    rw [symIdemTail_add_eq_symIdemRight, hsub1, hsub2]
    exact pieri_slice_alg_id β α hhor hk μ hβμ hμα
  exact hgen (p := N - m) (k := N - a) (Nat.add_sub_cancel' (hma.trans haN)) (by omega) (by omega)
    β μ α hhor hβμ hμα

/-- **Exact `S_a`-averaging identity in `ℂ[S_N]`**:
for `m ≤ a ≤ N`, `IsHorizStripOver β α`, `β ≤ μ ≤ α`,
`P = e_β * e_α * symIdemTail (m ≤ N)`, and `F = e_μ * e_α * symIdemTail (a ≤ N)`:
`avgBlockLeft (a ≤ N) (e_μ * P * e_μ) = ((w(α \ μ, α \ β) / C(N - m, N - a)) * (f^β / f^μ)) • F`. -/
private theorem avgBlockLeft_pieriTail_eq {m a N : ℕ} (hma : m ≤ a) (haN : a ≤ N)
    (β : Nat.Partition m) (μ : Nat.Partition a) (α : Nat.Partition N)
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition α))
    (hβμ : YoungDiagram.ofPartition β ≤ YoungDiagram.ofPartition μ)
    (hμα : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition α) :
    let P := blockLeftAlg (hma.trans haN) (centralIdempotent β) * centralIdempotent α *
      symIdemTail (hma.trans haN)
    let F := blockLeftAlg haN (centralIdempotent μ) * centralIdempotent α * symIdemTail haN
    avgBlockLeft haN (blockLeftAlg haN (centralIdempotent μ) * P *
        blockLeftAlg haN (centralIdempotent μ)) =
      (((sliceWeight ((YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition μ).cells)
            ((YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition β).cells) /
            (((N - m).choose (N - a) : ℕ) : ℚ) : ℚ) : ℂ) *
        (spechtChar β 1 / spechtChar μ 1)) • F := by
  intro P F
  have hhor_μα : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition α) :=
    ⟨hμα, fun x hx y hy hcol =>
      hhor.2 x (Finset.sdiff_subset_sdiff (Subset.refl _) (YoungDiagram.cells_subset_iff.2 hβμ) hx)
        y (Finset.sdiff_subset_sdiff (Subset.refl _) (YoungDiagram.cells_subset_iff.2 hβμ) hy) hcol⟩
  set X := avgBlockLeft haN (blockLeftAlg haN (centralIdempotent μ) * P *
    blockLeftAlg haN (centralIdempotent μ))
  have hF_comm_blk : ∀ σ : Perm (Fin a),
      MonoidAlgebra.single (blockPerm haN σ 1) (1 : ℂ) * F =
        F * MonoidAlgebra.single (blockPerm haN σ 1) (1 : ℂ) := fun σ => by
    have hs : MonoidAlgebra.single (blockPerm haN σ 1) (1 : ℂ) =
        blockLeftAlg haN (MonoidAlgebra.single σ 1) :=
      (blockLeftAlg_single haN σ 1).symm
    simp only [F]
    calc MonoidAlgebra.single (blockPerm haN σ 1) (1 : ℂ) *
          (blockLeftAlg haN (centralIdempotent μ) * centralIdempotent α * symIdemTail haN)
        = blockLeftAlg haN (MonoidAlgebra.single σ 1 * centralIdempotent μ) *
          centralIdempotent α * symIdemTail haN := by
            rw [hs, ← mul_assoc, ← mul_assoc, ← map_mul]
      _ = blockLeftAlg haN (centralIdempotent μ * MonoidAlgebra.single σ 1) *
          centralIdempotent α * symIdemTail haN := by
            rw [centralIdempotent_mul_comm μ]
      _ = blockLeftAlg haN (centralIdempotent μ) *
          (blockLeftAlg haN (MonoidAlgebra.single σ 1) * centralIdempotent α) *
            symIdemTail haN := by
            rw [map_mul, mul_assoc (blockLeftAlg haN (centralIdempotent μ))]
      _ = blockLeftAlg haN (centralIdempotent μ) * centralIdempotent α *
          (blockLeftAlg haN (MonoidAlgebra.single σ 1) * symIdemTail haN) := by
            rw [centralIdempotent_mul_comm α _, ← mul_assoc (blockLeftAlg haN
              (centralIdempotent μ)),
              mul_assoc (blockLeftAlg haN (centralIdempotent μ) * centralIdempotent α)]
      _ = blockLeftAlg haN (centralIdempotent μ) * centralIdempotent α * symIdemTail haN *
          MonoidAlgebra.single (blockPerm haN σ 1) (1 : ℂ) := by
            rw [← symIdemTail_mul_comm_blockLeftAlg haN (MonoidAlgebra.single σ 1), ← mul_assoc,
              ← hs]
  have hF_abs_inner_left : F * (blockLeftAlg haN (centralIdempotent μ) * P *
      blockLeftAlg haN (centralIdempotent μ)) =
      blockLeftAlg haN (centralIdempotent μ) * P * blockLeftAlg haN (centralIdempotent μ) := by
    have hsym_P : symIdemTail haN * P = P := by
      simp only [P]
      have hcomm1 : symIdemTail haN * blockLeftAlg (hma.trans haN) (centralIdempotent β) =
          blockLeftAlg (hma.trans haN) (centralIdempotent β) * symIdemTail haN := by
        rw [← blockLeftAlg_comp hma haN, symIdemTail_mul_comm_blockLeftAlg haN]
      rw [← mul_assoc, ← mul_assoc, hcomm1, mul_assoc (blockLeftAlg (hma.trans haN)
        (centralIdempotent β)),
        centralIdempotent_mul_comm α (symIdemTail haN),
        ← mul_assoc (blockLeftAlg (hma.trans haN) (centralIdempotent β)),
        mul_assoc (blockLeftAlg (hma.trans haN) (centralIdempotent β) * centralIdempotent α),
        symIdemTail_mul_of_le_left hma haN]
    have hα_P : centralIdempotent α * P = P := by
      simp only [P]
      rw [← mul_assoc, ← mul_assoc, ← centralIdempotent_mul_comm,
        mul_assoc (blockLeftAlg (hma.trans haN) (centralIdempotent β)),
        centralIdempotent_mul_self]
    calc F * (blockLeftAlg haN (centralIdempotent μ) * P * blockLeftAlg haN (centralIdempotent μ))
        = (blockLeftAlg haN (centralIdempotent μ) * centralIdempotent α) *
            (symIdemTail haN * blockLeftAlg haN (centralIdempotent μ)) * P *
            blockLeftAlg haN (centralIdempotent μ) := by simp only [F, mul_assoc]
      _ = (blockLeftAlg haN (centralIdempotent μ) * centralIdempotent α) *
            (blockLeftAlg haN (centralIdempotent μ) * symIdemTail haN) * P *
            blockLeftAlg haN (centralIdempotent μ) := by
            rw [symIdemTail_mul_comm_blockLeftAlg]
      _ = (blockLeftAlg haN (centralIdempotent μ) * blockLeftAlg haN (centralIdempotent μ)) *
            (centralIdempotent α * (symIdemTail haN * P)) *
            blockLeftAlg haN (centralIdempotent μ) := by
            simp only [mul_assoc]
            rw [← mul_assoc (centralIdempotent α) (blockLeftAlg haN (centralIdempotent μ)),
              ← centralIdempotent_mul_comm α (blockLeftAlg haN (centralIdempotent μ)),
              mul_assoc (blockLeftAlg haN (centralIdempotent μ)) (centralIdempotent α)]
      _ = blockLeftAlg haN (centralIdempotent μ) * P * blockLeftAlg haN (centralIdempotent μ) := by
            rw [← map_mul, centralIdempotent_mul_self, hsym_P, hα_P]
  have hF_abs_inner_right : (blockLeftAlg haN (centralIdempotent μ) * P *
      blockLeftAlg haN (centralIdempotent μ)) * F =
      blockLeftAlg haN (centralIdempotent μ) * P * blockLeftAlg haN (centralIdempotent μ) := by
    have hP_star : starAlg P = P := by
      have hcomm := symIdemTail_mul_comm_blockLeftAlg (hma.trans haN) (centralIdempotent β)
      have hPeq : P = (blockLeftAlg (hma.trans haN) (centralIdempotent β) *
          symIdemTail (hma.trans haN)) * centralIdempotent α := by
        simp only [P, mul_assoc, ← centralIdempotent_mul_comm]
      rw [hPeq, starAlg_mul, starAlg_mul, starAlg_centralIdempotent, starAlg_symIdemTail,
        starAlg_blockLeftAlg, starAlg_centralIdempotent, hcomm, ← centralIdempotent_mul_comm]
    have hF_star : starAlg F = F := by
      have hcomm := symIdemTail_mul_comm_blockLeftAlg haN (centralIdempotent μ)
      have hFeq : F = (blockLeftAlg haN (centralIdempotent μ) * symIdemTail haN) *
          centralIdempotent α := by
        simp only [F, mul_assoc, ← centralIdempotent_mul_comm]
      rw [hFeq, starAlg_mul, starAlg_mul, starAlg_centralIdempotent, starAlg_symIdemTail,
        starAlg_blockLeftAlg, starAlg_centralIdempotent, hcomm, ← centralIdempotent_mul_comm]
    have h := congrArg starAlg hF_abs_inner_left
    rwa [starAlg_mul, starAlg_mul, starAlg_mul, hF_star, hP_star, starAlg_blockLeftAlg,
      starAlg_centralIdempotent, ← mul_assoc (blockLeftAlg haN (centralIdempotent μ)) P] at h
  have hFX : F * X = X := by
    rw [← avgBlockLeft_mul_left_comm haN F _ hF_comm_blk, hF_abs_inner_left]
  have hXF : X * F = X := by
    rw [← avgBlockLeft_mul_right_comm haN _ F hF_comm_blk, hF_abs_inner_right]
  have hmult := multiplicity_one_avgBlockLeft haN μ α hhor_μα X hFX hXF (avgBlockLeft_comm haN _)
  have hP_idem : P * P = P := by
    simp only [P]
    rw [mul_three_mul_three _ _ _ _ _ _ (centralIdempotent_mul_comm α _).symm
      (symIdemTail_mul_comm_blockLeftAlg (hma.trans haN) _) (centralIdempotent_mul_comm α _),
      ← map_mul, centralIdempotent_mul_self, centralIdempotent_mul_self, symIdemTail_mul_self]
  have htrP : LinearMap.trace ℂ (spechtSpace α) (spechtAct α P) = spechtChar β 1 := by
    have hP_re : P = (blockLeftAlg (hma.trans haN) (centralIdempotent β) *
        symIdemTail (hma.trans haN)) * centralIdempotent α := by
      simp only [P, mul_assoc, ← centralIdempotent_mul_comm]
    rw [hP_re, spechtAct_mul, spechtAct_centralIdempotent, ite_eq_left rfl, one_smul,
      LinearMap.comp_id, trace_blockLeftAlg_centralIdempotent_mul_symIdemTail (hma.trans haN) β α,
      ite_eq_left hhor]
  have htrX : LinearMap.trace ℂ (spechtSpace α) (spechtAct α X) =
      ((sliceWeight ((YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition μ).cells)
          ((YoungDiagram.ofPartition α).cells \ (YoungDiagram.ofPartition β).cells) /
          (((N - m).choose (N - a) : ℕ) : ℚ) : ℚ) : ℂ) * spechtChar β 1 := by
    rw [trace_spechtAct_avgBlockLeft haN α]
    have h1 : LinearMap.trace ℂ (spechtSpace α)
        (spechtAct α (blockLeftAlg haN (centralIdempotent μ) * P *
          blockLeftAlg haN (centralIdempotent μ))) =
        LinearMap.trace ℂ (spechtSpace α)
          (spechtAct α (P * blockLeftAlg haN (centralIdempotent μ) * P)) := by
      calc LinearMap.trace ℂ (spechtSpace α)
            (spechtAct α (blockLeftAlg haN (centralIdempotent μ) * P *
              blockLeftAlg haN (centralIdempotent μ)))
          = LinearMap.trace ℂ (spechtSpace α)
            (spechtAct α (blockLeftAlg haN (centralIdempotent μ) *
              (blockLeftAlg haN (centralIdempotent μ) * P))) := by
            rw [spechtAct_mul, LinearMap.trace_comp_comm', ← spechtAct_mul]
        _ = LinearMap.trace ℂ (spechtSpace α)
            (spechtAct α (blockLeftAlg haN (centralIdempotent μ) * (P * P))) := by
            rw [← mul_assoc, ← map_mul, centralIdempotent_mul_self, hP_idem]
        _ = LinearMap.trace ℂ (spechtSpace α)
            (spechtAct α (P * (blockLeftAlg haN (centralIdempotent μ) * P))) := by
            rw [← mul_assoc, spechtAct_mul, LinearMap.trace_comp_comm', ← spechtAct_mul]
        _ = LinearMap.trace ℂ (spechtSpace α)
            (spechtAct α (P * blockLeftAlg haN (centralIdempotent μ) * P)) := by
            rw [← mul_assoc P (blockLeftAlg haN (centralIdempotent μ)) P]
    rw [h1, pieri_slice_alg_id_tail hma haN β μ α hhor hβμ hμα, spechtAct_smul, map_smul,
      htrP, smul_eq_mul]
  rw [hmult, htrX, mul_div_assoc]

end MultiplicityOneAvg

/-! ## Section 3B (Part 2): Canonical `k`-contraction and Shared Schmidt-Rank Bound (Family 2) -/

section ContractionAndSharedSchmidt

open scoped ComplexOrder

/-- Join `f : Fin a → α` and `g : Fin (N - a) → α` into `Fin N → α` via `blockEquiv ha`. -/
@[expose] def joinFin {a N : ℕ} (ha : a ≤ N) {α : Type*}
    (f : Fin a → α) (g : Fin (N - a) → α) : Fin N → α :=
  fun i => Sum.elim f g ((blockEquiv ha).symm i)

private theorem joinFin_blockEquiv_inl {a N : ℕ} (ha : a ≤ N) {α : Type*}
    (f : Fin a → α) (g : Fin (N - a) → α) (i : Fin a) :
    joinFin ha f g (blockEquiv ha (Sum.inl i)) = f i := by
  simp [joinFin]

private theorem joinFin_blockEquiv_inr {a N : ℕ} (ha : a ≤ N) {α : Type*}
    (f : Fin a → α) (g : Fin (N - a) → α) (j : Fin (N - a)) :
    joinFin ha f g (blockEquiv ha (Sum.inr j)) = g j := by
  simp [joinFin]

private theorem joinFin_comp_blockPerm {a N : ℕ} (ha : a ≤ N) {α : Type*}
    (f : Fin a → α) (g : Fin (N - a) → α) (σ : Perm (Fin a)) (τ : Perm (Fin (N - a))) :
    joinFin ha f g ∘ blockPerm ha σ τ = joinFin ha (f ∘ σ) (g ∘ τ) := by
  funext x
  obtain ⟨s, rfl⟩ := (blockEquiv ha).surjective x
  cases s with
  | inl i =>
    simp only [Function.comp_apply, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Perm.sumCongr_apply, Sum.map_inl, joinFin_blockEquiv_inl]
  | inr j =>
    simp only [Function.comp_apply, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Perm.sumCongr_apply, Sum.map_inr, joinFin_blockEquiv_inr]

theorem sum_fin_eq_sum_joinFin {a N D : ℕ} (ha : a ≤ N) (F : (Fin N → Fin D) → ℂ) :
    ∑ x : Fin N → Fin D, F x =
      ∑ f : Fin a → Fin D, ∑ g : Fin (N - a) → Fin D, F (joinFin ha f g) := by
  rw [← Fintype.sum_prod_type']
  let e : ((Fin a → Fin D) × (Fin (N - a) → Fin D)) ≃ (Fin N → Fin D) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (blockEquiv ha)
      (Equiv.refl _))
  exact (Fintype.sum_equiv e (fun p => F (joinFin ha p.1 p.2)) F fun _ => rfl).symm

/-- Join `fL : Fin (s - k) → α` and `c : Fin k → α` into `Fin s → α` (with `c` in the last `k`
slots). -/
@[expose] def joinTail {s k : ℕ} (hks : k ≤ s) {α : Type*}
    (fL : Fin (s - k) → α) (c : Fin k → α) : Fin s → α :=
  joinFin (Nat.sub_le s k) fL (c ∘ finCongr (Nat.sub_sub_self hks))

/-- Join `c : Fin k → α` and `gR : Fin (q - k) → α` into `Fin q → α` (with `c` in the first
`k` slots). -/
@[expose] def joinHead {q k : ℕ} (hkq : k ≤ q) {α : Type*}
    (c : Fin k → α) (gR : Fin (q - k) → α) : Fin q → α :=
  joinFin hkq c gR

theorem joinTail_apply_lt {s k : ℕ} (hks : k ≤ s) {α : Type*}
    (fL : Fin (s - k) → α) (c : Fin k → α) (i : Fin s) (hi : i.val < s - k) :
    joinTail hks fL c i = fL ⟨i.val, hi⟩ := by
  have h : i = blockEquiv (Nat.sub_le s k) (Sum.inl ⟨i.val, hi⟩) := by ext; simp [blockEquiv]
  conv_lhs => rw [h]
  simp [joinTail, joinFin]

theorem joinTail_apply_ge {s k : ℕ} (hks : k ≤ s) {α : Type*}
    (fL : Fin (s - k) → α) (c : Fin k → α) (i : Fin s) (hi : s - k ≤ i.val) :
    joinTail hks fL c i = c ⟨i.val - (s - k), by omega⟩ := by
  have h : i = blockEquiv (Nat.sub_le s k) (Sum.inr ⟨i.val - (s - k), by omega⟩) := by
    ext; simp [blockEquiv]; omega
  conv_lhs => rw [h]
  simp [joinTail, joinFin]

theorem joinHead_apply_lt {q k : ℕ} (hkq : k ≤ q) {α : Type*}
    (c : Fin k → α) (gR : Fin (q - k) → α) (j : Fin q) (hj : j.val < k) :
    joinHead hkq c gR j = c ⟨j.val, hj⟩ := by
  have h : j = blockEquiv hkq (Sum.inl ⟨j.val, hj⟩) := by ext; simp [blockEquiv]
  conv_lhs => rw [h]
  simp [joinHead, joinFin]

theorem joinHead_apply_ge {q k : ℕ} (hkq : k ≤ q) {α : Type*}
    (c : Fin k → α) (gR : Fin (q - k) → α) (j : Fin q) (hj : k ≤ j.val) :
    joinHead hkq c gR j = gR ⟨j.val - k, by omega⟩ := by
  have h : j = blockEquiv hkq (Sum.inr ⟨j.val - k, by omega⟩) := by
    ext; simp [blockEquiv]; omega
  conv_lhs => rw [h]
  simp [joinHead, joinFin]

private theorem joinTail_comp_blockPerm_left {s k : ℕ} (hks : k ≤ s) {α : Type*}
    (fL : Fin (s - k) → α) (c : Fin k → α) (σ : Perm (Fin (s - k))) :
    joinTail hks fL c ∘ blockPerm (Nat.sub_le s k) σ 1 = joinTail hks (fL ∘ σ) c := by
  simp only [joinTail, joinFin_comp_blockPerm, Equiv.Perm.coe_one, Function.comp_id]

private theorem joinTail_comp_blockPerm_right {s k : ℕ} (hks : k ≤ s) {α : Type*}
    (fL : Fin (s - k) → α) (c : Fin k → α) (τ : Perm (Fin (s - (s - k)))) :
    joinTail hks fL c ∘ blockPerm (Nat.sub_le s k) 1 τ =
      joinTail hks fL (c ∘ (finCongr (Nat.sub_sub_self hks)).permCongr τ) := by
  simp only [joinTail, joinFin_comp_blockPerm, Equiv.Perm.coe_one, Function.comp_id]
  rfl

theorem sum_fin_eq_sum_joinTail {s k D : ℕ} (hks : k ≤ s) (F : (Fin s → Fin D) → ℂ) :
    ∑ x : Fin s → Fin D, F x =
      ∑ fL : Fin (s - k) → Fin D, ∑ c : Fin k → Fin D, F (joinTail hks fL c) := by
  rw [sum_fin_eq_sum_joinFin (Nat.sub_le s k) F]
  refine Finset.sum_congr rfl fun fL _ => ?_
  let e : (Fin k → Fin D) ≃ (Fin (s - (s - k)) → Fin D) :=
    Equiv.arrowCongr (finCongr (Nat.sub_sub_self hks)).symm (Equiv.refl _)
  exact (Fintype.sum_equiv e (fun c => F (joinTail hks fL c))
    (fun g => F (joinFin (Nat.sub_le s k) fL g)) fun _ => rfl).symm

theorem sum_fin_eq_sum_joinHead {q k D : ℕ} (hkq : k ≤ q) (F : (Fin q → Fin D) → ℂ) :
    ∑ x : Fin q → Fin D, F x =
      ∑ c : Fin k → Fin D, ∑ gR : Fin (q - k) → Fin D, F (joinHead hkq c gR) :=
  sum_fin_eq_sum_joinFin hkq F

/-- Canonical `k`-matching `Fin s ⇀ Fin q`: matches the last `k` left slots with the first `k`
right slots. -/
private def canonM {s q : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q) : Fin s → Option (Fin q) :=
  fun i => if h : s - k ≤ i.val then some ⟨i.val - (s - k), by omega⟩ else none

private theorem isPInj_canonM {s q : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q) :
    IsPInj (canonM k hks hkq) := by
  intro l l' j hl hl'
  simp only [canonM] at hl hl'
  split_ifs at hl hl' with h1 h2
  have hval := congrArg Fin.val (Option.some_injective _ (hl.trans hl'.symm))
  exact Fin.ext (by simp at hval; omega)

private theorem card_msupp_canonM {s q : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q) :
    (msupp (canonM k hks hkq)).card = k := by
  have heq : msupp (canonM k hks hkq) =
      (Finset.univ : Finset (Fin k)).image (fun j => ⟨s - k + j.val, by omega⟩) := by
    ext i
    simp only [mem_msupp, canonM, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_cases h : s - k ≤ i.val
      · exact ⟨⟨i.val - (s - k), by omega⟩, Fin.ext (by simp; omega)⟩
      · simp [h] at hi
    · rintro ⟨j, rfl⟩
      simp [show s - k ≤ s - k + j.val by omega]
  rw [heq, Finset.card_image_of_injective _ (fun j₁ j₂ h => by
    have hv := congrArg Fin.val h
    exact Fin.ext (by simp at hv; omega)), Finset.card_univ, Fintype.card_fin]

/-- Canonical `k`-contraction `T_k(a, w) : (Fin (s - k) → Fin D) → (Fin (q - k) → Fin D) → ℂ`. -/
@[expose] noncomputable def contractK {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ)
    (fL : Fin (s - k) → Fin D) (gR : Fin (q - k) → Fin D) : ℂ :=
  ∑ c : Fin k → Fin D, a (joinTail hks fL c) * star (w (joinHead hkq c gR))

private theorem contractK_normSq {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) :
    ∑ fL : Fin (s - k) → Fin D, ∑ gR : Fin (q - k) → Fin D,
        star (contractK k hks hkq a w fL gR) * contractK k hks hkq a w fL gR =
      mVal a w (canonM k hks hkq) := by
  unfold mVal
  rw [sum_fin_eq_sum_joinTail hks]
  simp_rw [sum_fin_eq_sum_joinHead hkq]
  refine Finset.sum_congr rfl fun fL _ => ?_
  have hswap : ∑ c1 : Fin k → Fin D, ∑ c2 : Fin k → Fin D, ∑ gR : Fin (q - k) → Fin D,
      star (a (joinTail hks fL c1)) * star (w (joinHead hkq c2 gR)) *
        (a (mLeft (canonM k hks hkq) (joinTail hks fL c1) (joinHead hkq c2 gR)) *
         w (mRight (canonM k hks hkq) (joinTail hks fL c1) (joinHead hkq c2 gR))) =
      ∑ gR : Fin (q - k) → Fin D, ∑ c1 : Fin k → Fin D, ∑ c2 : Fin k → Fin D,
        star (a (joinTail hks fL c1)) * star (w (joinHead hkq c2 gR)) *
          (a (joinTail hks fL c2) * w (joinHead hkq c1 gR)) := by
    have hL : ∀ c1 c2 gR,
        mLeft (canonM k hks hkq) (joinTail hks fL c1) (joinHead hkq c2 gR) =
          joinTail hks fL c2 := by
      intro c1 c2 gR; funext i
      by_cases hi : s - k ≤ i.val
      · rw [mLeft_of_some (show canonM k hks hkq i = some ⟨i.val - (s - k),
          by omega⟩ by simp [canonM, hi]),
          joinHead_apply_lt hkq c2 gR _ (by simp; omega), joinTail_apply_ge hks fL c2 i hi]
      · rw [mLeft_of_none (show canonM k hks hkq i = none by simp [canonM, hi]),
          joinTail_apply_lt hks fL c1 i (by omega), joinTail_apply_lt hks fL c2 i (by omega)]
    have hR : ∀ c1 c2 gR,
        mRight (canonM k hks hkq) (joinTail hks fL c1) (joinHead hkq c2 gR) =
          joinHead hkq c1 gR := by
      intro c1 c2 gR; funext j
      by_cases hj : j.val < k
      · have hsome : canonM k hks hkq ⟨s - k + j.val, by omega⟩ = some j := by
          simp only [canonM, show s - k ≤ s - k + j.val by omega, ↓reduceDIte]
          congr 1; ext; simp
        rw [mRight_of_some (isPInj_canonM k hks hkq) hsome,
          joinTail_apply_ge hks fL c1 _ (by simp), joinHead_apply_lt hkq c1 gR j hj]
        congr 1; ext; simp
      · have hnot : ∀ l, canonM k hks hkq l ≠ some j := by
          intro l hl
          simp only [canonM] at hl
          split_ifs at hl with h1
          have := congrArg Fin.val (Option.some_injective _ hl)
          simp at this; omega
        rw [mRight_of_not hnot, joinHead_apply_ge hkq c2 gR j (by omega),
          joinHead_apply_ge hkq c1 gR j (by omega)]
    simp_rw [hL, hR]
    conv_lhs => enter [2, c1]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun gR _ => ?_
  simp only [contractK, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => by ring

private theorem contractK_tensorAction_blockLeftAlg {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (x : MonoidAlgebra ℂ (Perm (Fin (s - k)))) (a : (Fin s → Fin D) → ℂ)
    (w : (Fin q → Fin D) → ℂ) (fL : Fin (s - k) → Fin D) (gR : Fin (q - k) → Fin D) :
    contractK k hks hkq (tensorAction (blockLeftAlg (Nat.sub_le s k) x) *ᵥ a) w fL gR =
      (tensorAction x *ᵥ (fun fL' => contractK k hks hkq a w fL' gR)) fL := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [contractK]
  | add x₁ x₂ h₁ h₂ =>
    simp only [map_add, Matrix.add_mulVec, Pi.add_apply] at h₁ h₂ ⊢
    simp only [contractK, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | single σ r =>
    rw [blockLeftAlg_single, tensorAction_single, tensorAction_single,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [contractK, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    congr 1
    have hpm : ∀ {N : ℕ} (π : Perm (Fin N)) (v : (Fin N → Fin D) → ℂ) (f : Fin N → Fin D),
        (permTensorMat (d := D) π *ᵥ v) f = v (f ∘ π) := fun π v f => by
      simp [Matrix.mulVec, dotProduct, permTensorMat_apply]
    simp_rw [hpm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [joinTail_comp_blockPerm_left]

private theorem contractK_tensorAction_symIdemTail {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w) :
    contractK k hks hkq (tensorAction (symIdemTail (Nat.sub_le s k)) *ᵥ a) w =
      contractK k hks hkq a w := by
  funext fL gR
  unfold contractK symIdemTail
  rw [map_smul, map_sum, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  simp_rw [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ τ : Perm (Fin (s - (s - k))),
      ∑ c : Fin k → Fin D,
        (tensorAction (MonoidAlgebra.single (blockPerm (Nat.sub_le s k) 1 τ) (1 : ℂ)) *ᵥ a)
          (joinTail hks fL c) * star (w (joinHead hkq c gR)) =
      ∑ c : Fin k → Fin D, a (joinTail hks fL c) * star (w (joinHead hkq c gR)) := by
    intro τ
    let τ' : Perm (Fin k) := (finCongr (Nat.sub_sub_self hks)).permCongr τ
    have h1 : ∀ c : Fin k → Fin D,
        (tensorAction (MonoidAlgebra.single (blockPerm (Nat.sub_le s k) 1 τ) (1 : ℂ)) *ᵥ a)
          (joinTail hks fL c) = a (joinTail hks fL (c ∘ τ')) := fun c => by
      rw [tensorAction_single, one_smul]
      simp only [Matrix.mulVec, dotProduct, permTensorMat_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [joinTail_comp_blockPerm_right]
    simp_rw [h1]
    let eC : (Fin k → Fin D) ≃ (Fin k → Fin D) := Equiv.arrowCongr τ'⁻¹ (Equiv.refl _)
    refine Fintype.sum_equiv eC _ _ fun c => ?_
    have heC : eC c = c ∘ τ' := by funext j; simp [eC, Equiv.arrowCongr_apply, Equiv.Perm.inv_def]
    rw [heC]
    congr 2
    have hcomp : joinHead hkq (c ∘ τ') gR = joinHead hkq c gR ∘ blockPerm hkq τ' 1 := by
      simp only [joinHead, joinFin_comp_blockPerm, Equiv.Perm.coe_one, Function.comp_id]
    rw [hcomp, hw (blockPerm hkq τ' 1)]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]

/-- The Gram matrix of `contractK k hks hkq _ w` on `(Fin s → Fin D) → ℂ`. -/
private noncomputable def contractK_gram {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (w : (Fin q → Fin D) → ℂ) : Matrix (Fin s → Fin D) (Fin s → Fin D) ℂ :=
  Matrix.of fun f f' =>
    if ∀ i : Fin (s - k), f (Fin.castLE (Nat.sub_le s k) i) =
      f' (Fin.castLE (Nat.sub_le s k) i) then
      ∑ gR : Fin (q - k) → Fin D,
        w (joinHead hkq (fun j : Fin k => f ⟨s - k + j.val, by omega⟩) gR) *
        star (w (joinHead hkq (fun j : Fin k => f' ⟨s - k + j.val, by omega⟩) gR))
    else 0

private theorem star_dotProduct_contractK_gram {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) :
    star a ⬝ᵥ (contractK_gram k hks hkq w *ᵥ a) =
      ∑ fL : Fin (s - k) → Fin D, ∑ gR : Fin (q - k) → Fin D,
        star (contractK k hks hkq a w fL gR) * contractK k hks hkq a w fL gR := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [sum_fin_eq_sum_joinTail hks]
  have hinner : ∀ fL : Fin (s - k) → Fin D, ∀ c1 : Fin k → Fin D,
      star (a (joinTail hks fL c1)) *
        ∑ f' : Fin s → Fin D, contractK_gram k hks hkq w (joinTail hks fL c1) f' * a f' =
      ∑ gR : Fin (q - k) → Fin D, ∑ c2 : Fin k → Fin D,
        star (a (joinTail hks fL c1)) * w (joinHead hkq c1 gR) *
          (a (joinTail hks fL c2) * star (w (joinHead hkq c2 gR))) := by
    intro fL c1
    rw [sum_fin_eq_sum_joinTail hks]
    have hkill : ∀ fL' : Fin (s - k) → Fin D,
        ∑ c2 : Fin k → Fin D,
          contractK_gram k hks hkq w (joinTail hks fL c1) (joinTail hks fL' c2) *
            a (joinTail hks fL' c2) =
        if fL' = fL then
          ∑ c2 : Fin k → Fin D, (∑ gR : Fin (q - k) → Fin D,
            w (joinHead hkq c1 gR) * star (w (joinHead hkq c2 gR))) * a (joinTail hks fL c2)
        else 0 := by
      intro fL'
      by_cases hfl : fL' = fL
      · subst fL'
        rw [ite_eq_left rfl]
        refine Finset.sum_congr rfl fun c2 _ => ?_
        unfold contractK_gram
        simp only [Matrix.of_apply]
        have heq_lt : ∀ i : Fin (s - k),
            joinTail hks fL c1 (Fin.castLE (Nat.sub_le s k) i) =
              joinTail hks fL c2 (Fin.castLE (Nat.sub_le s k) i) := fun i => by
          rw [joinTail_apply_lt hks fL c1 _ i.isLt, joinTail_apply_lt hks fL c2 _ i.isLt]
        rw [ite_eq_left heq_lt]
        have hc1 : (fun j : Fin k => joinTail hks fL c1 ⟨s - k + j.val, by omega⟩) = c1 := by
          funext j; rw [joinTail_apply_ge hks fL c1 _ (by simp)]; congr 1; ext; simp
        have hc2 : (fun j : Fin k => joinTail hks fL c2 ⟨s - k + j.val, by omega⟩) = c2 := by
          funext j; rw [joinTail_apply_ge hks fL c2 _ (by simp)]; congr 1; ext; simp
        rw [hc1, hc2]
      · rw [ite_eq_right hfl]
        refine Finset.sum_eq_zero fun c2 _ => ?_
        unfold contractK_gram
        simp only [Matrix.of_apply]
        have hne : ¬ ∀ i : Fin (s - k),
            joinTail hks fL c1 (Fin.castLE (Nat.sub_le s k) i) =
              joinTail hks fL' c2 (Fin.castLE (Nat.sub_le s k) i) := by
          intro hall; apply hfl; funext i
          have := hall i
          rw [joinTail_apply_lt hks fL c1 _ i.isLt, joinTail_apply_lt hks fL' c2 _ i.isLt] at this
          exact this.symm
        rw [ite_eq_right hne, zero_mul]
    simp_rw [hkill]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun gR _ => Finset.sum_congr rfl fun c2 _ => by ring
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun fL _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun gR _ => ?_
  simp only [contractK, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem contractK_gram_comm_blockLeft {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (w : (Fin q → Fin D) → ℂ) (σ : Perm (Fin (s - k))) :
    permTensorMat (d := D) (blockPerm (Nat.sub_le s k) σ 1) * contractK_gram k hks hkq w =
      contractK_gram k hks hkq w * permTensorMat (d := D) (blockPerm (Nat.sub_le s k) σ 1) := by
  ext f f'
  rw [permTensorMat_mul_apply', mul_permTensorMat_apply']
  simp only [contractK_gram, Matrix.of_apply]
  have hinv : (blockPerm (Nat.sub_le s k) σ 1)⁻¹ = blockPerm (Nat.sub_le s k) σ⁻¹ 1 := by
    rw [← blockHom_apply (Nat.sub_le s k) (σ, 1), ← blockHom_apply (Nat.sub_le s k) (σ⁻¹, 1),
      ← map_inv]; simp
  have htail_L : ∀ j : Fin k,
      (f ∘ ⇑(blockPerm (Nat.sub_le s k) σ 1)) ⟨s - k + j.val, by omega⟩ = f ⟨s - k + j.val,
        by omega⟩ := by
    intro j
    have hidx : (⟨s - k + j.val, by omega⟩ : Fin s) =
        blockEquiv (Nat.sub_le s k) (Sum.inr ⟨j.val, by omega⟩) := by ext; simp [blockEquiv]
    simp only [Function.comp_apply]
    conv_lhs => rw [hidx, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp [← hidx]
  have htail_R : ∀ j : Fin k,
      (f' ∘ ⇑(blockPerm (Nat.sub_le s k) σ 1)⁻¹) ⟨s - k + j.val, by omega⟩ = f' ⟨s - k + j.val,
        by omega⟩ := by
    intro j
    rw [hinv]
    have hidx : (⟨s - k + j.val, by omega⟩ : Fin s) =
        blockEquiv (Nat.sub_le s k) (Sum.inr ⟨j.val, by omega⟩) := by ext; simp [blockEquiv]
    simp only [Function.comp_apply]
    conv_lhs => rw [hidx, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp [← hidx]
  have hcond : (∀ i : Fin (s - k),
        (f ∘ ⇑(blockPerm (Nat.sub_le s k) σ 1)) (Fin.castLE (Nat.sub_le s k) i) =
          f' (Fin.castLE (Nat.sub_le s k) i)) ↔
      (∀ i : Fin (s - k),
        f (Fin.castLE (Nat.sub_le s k) i) =
          (f' ∘ ⇑(blockPerm (Nat.sub_le s k) σ 1)⁻¹) (Fin.castLE (Nat.sub_le s k) i)) := by
    have hcast : ∀ (ρ : Perm (Fin (s - k))) (i : Fin (s - k)),
        blockPerm (Nat.sub_le s k) ρ 1 (Fin.castLE (Nat.sub_le s k) i) =
          Fin.castLE (Nat.sub_le s k) (ρ i) := fun ρ i => by
      have hi : Fin.castLE (Nat.sub_le s k) i = blockEquiv (Nat.sub_le s k) (Sum.inl i) := by
        ext; simp [blockEquiv]
      rw [hi, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      ext; simp [blockEquiv]
    rw [hinv]
    simp only [Function.comp_apply, hcast]
    constructor
    · intro h i; have := h (σ⁻¹ i); simpa using this
    · intro h i; have := h (σ i); simpa using this
  simp_rw [htail_L, htail_R]
  by_cases hc : ∀ i : Fin (s - k),
      (f ∘ ⇑(blockPerm (Nat.sub_le s k) σ 1)) (Fin.castLE (Nat.sub_le s k) i) =
        f' (Fin.castLE (Nat.sub_le s k) i)
  · rw [ite_eq_left hc, ite_eq_left (hcond.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.2 h))]

/-- The `S_s`-averaged density matrix `ρ(a) = (s!)⁻¹ ∑_σ (a_σ)(a_σ)^*`. -/
private noncomputable def rhoAvg {s D : ℕ} (a : (Fin s → Fin D) → ℂ) :
    Matrix (Fin s → Fin D) (Fin s → Fin D) ℂ :=
  ((s.factorial : ℂ)⁻¹) • ∑ σ : Perm (Fin s),
    Matrix.of fun f f' => (permTensorMat (d := D) σ *ᵥ a) f * star ((permTensorMat (d :=
      D) σ *ᵥ a) f')

private theorem permTensorMat_mul_rhoAvg_comm {s D : ℕ} (a : (Fin s → Fin D) → ℂ)
    (π : Perm (Fin s)) :
    permTensorMat (d := D) π * rhoAvg a = rhoAvg a * permTensorMat (d := D) π := by
  unfold rhoAvg
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine (Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_)
  ext f f'
  rw [permTensorMat_mul_apply', mul_permTensorMat_apply']
  simp only [Matrix.of_apply, Equiv.coe_mulLeft]
  have h1 : ∀ (ρ : Perm (Fin s)) (x : Fin s → Fin D),
      (permTensorMat (d := D) ρ *ᵥ a) x = a (x ∘ ⇑ρ) := fun ρ x => by
    simp [Matrix.mulVec, dotProduct, permTensorMat_apply]
  rw [h1, h1, h1, h1]
  have he1 : (f ∘ ⇑π) ∘ ⇑σ = f ∘ ⇑(π * σ) := by funext i; simp
  have he2 : (f' ∘ ⇑(π⁻¹)) ∘ ⇑(π * σ) = f' ∘ ⇑σ := by funext i; simp
  rw [he1, he2]

private theorem tensorAction_mul_rhoAvg_comm {s D : ℕ} (a : (Fin s → Fin D) → ℂ)
    (x : MonoidAlgebra ℂ (Perm (Fin s))) :
    tensorAction (d := D) x * rhoAvg a = rhoAvg a * tensorAction (d := D) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, Matrix.add_mul, Matrix.mul_add, h₁, h₂]
  | single π r =>
    rw [tensorAction_single, Matrix.smul_mul, Matrix.mul_smul, permTensorMat_mul_rhoAvg_comm]

private theorem avg_perm_quad_eq_trace {s D : ℕ} (a : (Fin s → Fin D) → ℂ)
    (G X : Matrix (Fin s → Fin D) (Fin s → Fin D) ℂ) :
    (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s),
        star (X *ᵥ (permTensorMat (d := D) σ *ᵥ a)) ⬝ᵥ
          (G *ᵥ (X *ᵥ (permTensorMat (d := D) σ *ᵥ a))) =
      Matrix.trace (G * X * rhoAvg a * Xᴴ) := by
  have hsingle : ∀ v : (Fin s → Fin D) → ℂ,
      star (X *ᵥ v) ⬝ᵥ (G *ᵥ (X *ᵥ v)) =
        Matrix.trace (G * X * (Matrix.of fun f f' => v f * star (v f')) * Xᴴ) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hsingle]
  unfold rhoAvg
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]

/-- Marked `k`-contraction squared norm averaged over `σ ∈ S_s`:
`markedNormSq k hks hkq μ a w = (s!)⁻¹ ∑_σ ‖contractK k (e_μ a_σ) w‖²`. -/
@[expose] noncomputable def markedNormSq {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (μ : Nat.Partition (s - k)) (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) : ℂ :=
  (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ fL : Fin (s - k) → Fin D, ∑ gR : Fin (q - k) → Fin D,
    star (contractK k hks hkq (tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)) *ᵥ
        (permTensorMat (d := D) σ *ᵥ a)) w fL gR) *
      contractK k hks hkq (tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)) *ᵥ
        (permTensorMat (d := D) σ *ᵥ a)) w fL gR

private theorem markedNormSq_nonneg {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (μ : Nat.Partition (s - k)) (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) :
    0 ≤ markedNormSq k hks hkq μ a w := by
  unfold markedNormSq
  refine mul_nonneg ?_ (Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun fL _ =>
    Finset.sum_nonneg fun gR _ => ?_)
  · rw [show ((s.factorial : ℂ)⁻¹) = ((((s.factorial : ℝ)⁻¹) : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.2 (inv_nonneg.2 (Nat.cast_nonneg _))
  · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.zero_le_real.2 (sq_nonneg _)

private theorem sum_markedNormSq_eq_avg_contractK {s q D : ℕ} (k : ℕ) (hks : k ≤ s) (hkq : k ≤ q)
    (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) :
    ∑ μ : Nat.Partition (s - k), markedNormSq k hks hkq μ a w =
      (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ fL : Fin (s - k) → Fin D, ∑ gR : Fin (q - k) →
        Fin D,
        star (contractK k hks hkq (permTensorMat (d := D) σ *ᵥ a) w fL gR) *
          contractK k hks hkq (permTensorMat (d := D) σ *ᵥ a) w fL gR := by
  unfold markedNormSq
  simp_rw [← star_dotProduct_contractK_gram, avg_perm_quad_eq_trace]
  have h1 : ∀ μ : Nat.Partition (s - k),
      Matrix.trace (contractK_gram k hks hkq w *
          tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)) * rhoAvg a *
          (tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)))ᴴ) =
        Matrix.trace (contractK_gram k hks hkq w *
          tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)) * rhoAvg a) := by
    intro μ
    rw [tensorAction_starAlg, starAlg_blockLeftAlg, starAlg_centralIdempotent]
    have hcomm := (tensorAction_mul_rhoAvg_comm a (blockLeftAlg (Nat.sub_le s k)
      (centralIdempotent μ))).symm
    have hmul : contractK_gram k hks hkq w *
          tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)) * rhoAvg a *
          tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)) =
        contractK_gram k hks hkq w *
          tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)) * rhoAvg a := by
      calc contractK_gram k hks hkq w *
            tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)) * rhoAvg a *
            tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ))
          = contractK_gram k hks hkq w *
            (tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)) *
              (rhoAvg a * tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)))) := by
              simp only [Matrix.mul_assoc]
        _ = contractK_gram k hks hkq w *
            ((tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)) *
              tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ))) * rhoAvg a) := by
              rw [hcomm, Matrix.mul_assoc]
        _ = contractK_gram k hks hkq w *
            tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)) * rhoAvg a := by
              rw [← map_mul, ← map_mul, centralIdempotent_mul_self, Matrix.mul_assoc]
    rw [hmul]
  simp_rw [h1]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← map_sum, ← map_sum,
    sum_centralIdempotent,
    map_one, map_one, Matrix.mul_one]
  have h1' : (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s),
      star ((1 : Matrix (Fin s → Fin D) (Fin s → Fin D) ℂ) *ᵥ (permTensorMat (d := D) σ *ᵥ a)) ⬝ᵥ
        (contractK_gram k hks hkq w *ᵥ ((1 : Matrix _ _ ℂ) *ᵥ (permTensorMat (d := D) σ *ᵥ a))) =
      Matrix.trace (contractK_gram k hks hkq w * 1 * rhoAvg a * (1 : Matrix _ _ ℂ)ᴴ) :=
    avg_perm_quad_eq_trace a (contractK_gram k hks hkq w) 1
  simp only [Matrix.one_mulVec, Matrix.mul_one, Matrix.conjTranspose_one] at h1'
  exact h1'.symm

/-- **Exact `S_s`-averaged marked Pieri contraction identity**:
for `k ≤ q ≤ s`, `β ⊢ s - q`, `μ ⊢ s - k`, `γ ⊢ s` with `IsHorizStripOver β γ`, `β ≤ μ ≤ γ`,
`centralProj γ *ᵥ a = a`, and `IsSymT w`:
`(s!)⁻¹ ∑_σ ‖contractK k (e_μ * P * a_σ) w‖² = (w(γ \ μ, γ \ β) / C(q, k)) * (f^β / f^μ) *
markedNormSq k μ a w`. -/
theorem avg_perm_contractK_pieriTail_eq {s q D : ℕ} {k : ℕ} (hkq : k ≤ q) (hqs : q ≤ s)
    (β : Nat.Partition (s - q)) (μ : Nat.Partition (s - k)) (γ : Nat.Partition s)
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition β) (YoungDiagram.ofPartition γ))
    (hβμ : YoungDiagram.ofPartition β ≤ YoungDiagram.ofPartition μ)
    (hμγ : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition γ)
    (a : (Fin s → Fin D) → ℂ) (ha : centralProj (d := D) γ *ᵥ a = a)
    (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w) :
    let hks : k ≤ s := hkq.trans hqs
    let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent β) * centralIdempotent γ *
      symIdemTail (Nat.sub_le s q)
    (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ fL : Fin (s - k) → Fin D, ∑ gR : Fin (q - k) →
      Fin D,
        star (contractK k hks hkq (tensorAction (blockLeftAlg (Nat.sub_le s k)
          (centralIdempotent μ) * P) *ᵥ
            (permTensorMat (d := D) σ *ᵥ a)) w fL gR) *
          contractK k hks hkq (tensorAction (blockLeftAlg (Nat.sub_le s k)
            (centralIdempotent μ) * P) *ᵥ
            (permTensorMat (d := D) σ *ᵥ a)) w fL gR =
      (((sliceWeight ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition μ).cells)
            ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition β).cells) /
            ((q.choose k : ℕ) : ℚ) : ℚ) : ℂ) *
        (spechtChar β 1 / spechtChar μ 1)) * markedNormSq k hks hkq μ a w := by
  intro hks P
  set G := contractK_gram k hks hkq w
  set eμ := blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)
  have hP_star : starAlg P = P := by
    have hcomm := symIdemTail_mul_comm_blockLeftAlg (Nat.sub_le s q) (centralIdempotent β)
    have hPeq : P = (blockLeftAlg (Nat.sub_le s q) (centralIdempotent β) *
        symIdemTail (Nat.sub_le s q)) * centralIdempotent γ := by
      simp only [P, mul_assoc, ← centralIdempotent_mul_comm]
    rw [hPeq, starAlg_mul, starAlg_mul, starAlg_centralIdempotent, starAlg_symIdemTail,
      starAlg_blockLeftAlg, starAlg_centralIdempotent, hcomm, ← centralIdempotent_mul_comm]
  have hP_idem : P * P = P := by
    simp only [P]
    rw [mul_three_mul_three _ _ _ _ _ _ (centralIdempotent_mul_comm γ _).symm
      (symIdemTail_mul_comm_blockLeftAlg (Nat.sub_le s q) _) (centralIdempotent_mul_comm γ _),
      ← map_mul, centralIdempotent_mul_self, centralIdempotent_mul_self, symIdemTail_mul_self]
  have heμ_star : starAlg eμ = eμ := by simp only [eμ, starAlg_blockLeftAlg,
    starAlg_centralIdempotent]
  -- Rewrite LHS as `Tr(G * T(eμ * P * eμ) * rhoAvg a)`
  have hLHS : (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ fL : Fin (s - k) → Fin D,
        ∑ gR : Fin (q - k) → Fin D,
          star (contractK k hks hkq (tensorAction (eμ * P) *ᵥ (permTensorMat (d :=
            D) σ *ᵥ a)) w fL gR) *
            contractK k hks hkq (tensorAction (eμ * P) *ᵥ (permTensorMat (d := D) σ *ᵥ a)) w fL gR =
      Matrix.trace (G * tensorAction (eμ * P * eμ) * rhoAvg a) := by
    simp_rw [← star_dotProduct_contractK_gram, avg_perm_quad_eq_trace]
    rw [tensorAction_starAlg, starAlg_mul, hP_star, heμ_star]
    congr 1
    calc G * tensorAction (eμ * P) * rhoAvg a * tensorAction (P * eμ)
        = G * (tensorAction (eμ * P) * (rhoAvg a * tensorAction (P * eμ))) := by
            simp only [Matrix.mul_assoc]
      _ = G * ((tensorAction (eμ * P) * tensorAction (P * eμ)) * rhoAvg a) := by
            rw [← tensorAction_mul_rhoAvg_comm, Matrix.mul_assoc]
      _ = G * tensorAction (eμ * P * eμ) * rhoAvg a := by
            rw [← map_mul, mul_assoc eμ P (P * eμ), ← mul_assoc P P eμ, hP_idem,
              ← mul_assoc eμ P eμ, Matrix.mul_assoc]
  -- Average over `S_{s - k}` using `contractK_gram_comm_blockLeft` and
  -- `tensorAction_mul_rhoAvg_comm`
  have havg_tr : ∀ Y : MonoidAlgebra ℂ (Perm (Fin s)),
      Matrix.trace (G * tensorAction (d := D) Y * rhoAvg a) =
        Matrix.trace (G * tensorAction (d := D) (avgBlockLeft (Nat.sub_le s k) Y) * rhoAvg a) := by
    intro Y
    unfold avgBlockLeft
    rw [map_smul, map_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    have hterm : ∀ σ : Perm (Fin (s - k)),
        Matrix.trace (G * tensorAction (d := D)
          (MonoidAlgebra.single (blockPerm (Nat.sub_le s k) σ 1) 1 * Y *
            MonoidAlgebra.single (blockPerm (Nat.sub_le s k) σ⁻¹ 1) 1) * rhoAvg a) =
        Matrix.trace (G * tensorAction (d := D) Y * rhoAvg a) := by
      intro σ
      rw [map_mul, map_mul, tensorAction_single, tensorAction_single, one_smul, one_smul]
      set U := permTensorMat (d := D) (blockPerm (Nat.sub_le s k) σ 1)
      set Uinv := permTensorMat (d := D) (blockPerm (Nat.sub_le s k) σ⁻¹ 1)
      have hUU : Uinv * U = 1 := by
        rw [← permTensorMat_mul, ← blockHom_apply (Nat.sub_le s k) (σ⁻¹, 1),
          ← blockHom_apply (Nat.sub_le s k) (σ, 1), ← map_mul, Prod.mk_mul_mk, inv_mul_cancel,
          one_mul, show (1, 1) = (1 : Perm (Fin (s - k)) × Perm (Fin (s - (s - k)))) from rfl,
          map_one, permTensorMat_one]
      have hGU : G * U = U * G := (contractK_gram_comm_blockLeft k hks hkq w σ).symm
      have hRU : Uinv * rhoAvg a = rhoAvg a * Uinv := permTensorMat_mul_rhoAvg_comm a _
      calc Matrix.trace (G * (U * tensorAction Y * Uinv) * rhoAvg a)
          = Matrix.trace ((U * G * tensorAction Y * rhoAvg a) * Uinv) := by
            congr 1
            calc G * (U * tensorAction Y * Uinv) * rhoAvg a
                = (G * U) * tensorAction Y * (Uinv * rhoAvg a) := by simp only [Matrix.mul_assoc]
              _ = (U * G) * tensorAction Y * (rhoAvg a * Uinv) := by rw [hGU, hRU]
              _ = (U * G * tensorAction Y * rhoAvg a) * Uinv := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Uinv * (U * G * tensorAction Y * rhoAvg a)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Uinv * U) * (G * tensorAction Y * rhoAvg a)) := by
            congr 1; simp only [Matrix.mul_assoc]
        _ = Matrix.trace (G * tensorAction Y * rhoAvg a) := by rw [hUU, Matrix.one_mul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]
  rw [hLHS, havg_tr (eμ * P * eμ)]
  have havg_eq := avgBlockLeft_pieriTail_eq (show s - q ≤ s - k by omega) (Nat.sub_le s k)
    β μ γ hhor hβμ hμγ
  have hsub1 : s - (s - q) = q := Nat.sub_sub_self hqs
  have hsub2 : s - (s - k) = k := Nat.sub_sub_self hks
  rw [hsub1, hsub2] at havg_eq
  rw [havg_eq, map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  -- Show `Tr(G * T(eμ * eγ * symIdemTail) * rhoAvg a) = markedNormSq k μ a w`
  have hγ_rho : tensorAction (d := D) (centralIdempotent γ) * rhoAvg a = rhoAvg a := by
    unfold rhoAvg
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    ext f f'
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have h1 : ∑ x, tensorAction (d := D) (centralIdempotent γ) f x *
        ((permTensorMat (d := D) σ *ᵥ a) x * star ((permTensorMat (d := D) σ *ᵥ a) f')) =
        (tensorAction (d := D) (centralIdempotent γ) *ᵥ (permTensorMat (d := D) σ *ᵥ a)) f *
          star ((permTensorMat (d := D) σ *ᵥ a) f') := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    rw [h1]
    have hcomm : tensorAction (d := D) (centralIdempotent γ) * permTensorMat (d := D) σ =
        permTensorMat (d := D) σ * tensorAction (d := D) (centralIdempotent γ) := by
      rw [show permTensorMat (d := D) σ = tensorAction (d := D) (MonoidAlgebra.single σ 1) by
        rw [tensorAction_single, one_smul], ← map_mul, ← map_mul, centralIdempotent_mul_comm]
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, show tensorAction (d :=
      D) (centralIdempotent γ) =
      centralProj (d := D) γ from rfl, ha]
  have hsym_G : G * tensorAction (d := D) (symIdemTail (Nat.sub_le s k)) = G := by
    ext f f'
    unfold symIdemTail
    rw [map_smul, map_sum, Matrix.mul_smul, Matrix.mul_sum, Matrix.smul_apply, Matrix.sum_apply]
    have hterm : ∀ τ : Perm (Fin (s - (s - k))),
        (G * tensorAction (d := D) (MonoidAlgebra.single (blockPerm (Nat.sub_le s k) 1 τ) 1)) f f' =
          G f f' := by
      intro τ
      rw [tensorAction_single, one_smul, mul_permTensorMat_apply']
      simp only [G, contractK_gram, Matrix.of_apply]
      have hinv : (blockPerm (Nat.sub_le s k) 1 τ)⁻¹ = blockPerm (Nat.sub_le s k) 1 τ⁻¹ := by
        rw [← blockHom_apply (Nat.sub_le s k) (1, τ), ← blockHom_apply (Nat.sub_le s k) (1, τ⁻¹),
          ← map_inv]; simp
      have hhead : ∀ i : Fin (s - k),
          (f' ∘ ⇑(blockPerm (Nat.sub_le s k) 1 τ)⁻¹) (Fin.castLE (Nat.sub_le s k) i) =
            f' (Fin.castLE (Nat.sub_le s k) i) := fun i => by
        have hi : Fin.castLE (Nat.sub_le s k) i = blockEquiv (Nat.sub_le s k) (Sum.inl i) := by
          ext; simp [blockEquiv]
        simp only [Function.comp_apply, hinv]
        conv_lhs => rw [hi, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        simp [← hi]
      simp_rw [hhead]
      split_ifs with h
      · refine Finset.sum_congr rfl fun gR _ => ?_
        congr 2
        let τ' : Perm (Fin k) := (finCongr (Nat.sub_sub_self hks)).permCongr τ⁻¹
        have hcomp : joinHead hkq (fun j : Fin k => (f' ∘ ⇑(blockPerm
          (Nat.sub_le s k) 1 τ)⁻¹) ⟨s - k + j.val, by omega⟩) gR =
            joinHead hkq (fun j : Fin k => f' ⟨s - k + j.val,
              by omega⟩) gR ∘ ⇑(blockPerm hkq τ' 1) := by
          rw [show joinHead hkq (fun j : Fin k => f' ⟨s - k + j.val,
            by omega⟩) gR ∘ ⇑(blockPerm hkq τ' 1) =
            joinHead hkq ((fun j : Fin k => f' ⟨s - k + j.val, by omega⟩) ∘ ⇑τ') gR by
            simp only [joinHead, joinFin_comp_blockPerm, Equiv.Perm.coe_one, Function.comp_id]]
          congr 1; funext j
          have hj : (⟨s - k + j.val, by omega⟩ : Fin s) =
              blockEquiv (Nat.sub_le s k) (Sum.inr ⟨j.val, by omega⟩) := by ext; simp [blockEquiv]
          simp only [Function.comp_apply, hinv]
          conv_lhs => rw [hj, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
          exact congrArg f' (Fin.ext (by
            simp only [blockEquiv, τ', Equiv.permCongr_apply, Equiv.trans_apply,
              Perm.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply,
              Fin.val_cast, Fin.val_natAdd]
            congr 3))
        rw [hcomp, hw (blockPerm hkq τ' 1)]
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
        one_mul]
  have hF_re : eμ * centralIdempotent γ * symIdemTail (Nat.sub_le s k) =
      symIdemTail (Nat.sub_le s k) * eμ * centralIdempotent γ := by
    rw [symIdemTail_mul_comm_blockLeftAlg, mul_assoc eμ, ← centralIdempotent_mul_comm γ,
      ← mul_assoc]
  rw [hF_re, map_mul, map_mul, ← Matrix.mul_assoc G, ← Matrix.mul_assoc G, hsym_G,
    Matrix.mul_assoc (G * tensorAction eμ), hγ_rho]
  unfold markedNormSq
  simp_rw [← star_dotProduct_contractK_gram, avg_perm_quad_eq_trace]
  rw [tensorAction_starAlg, heμ_star]
  congr 1
  symm
  calc G * tensorAction eμ * rhoAvg a * tensorAction eμ
      = G * (tensorAction eμ * (rhoAvg a * tensorAction eμ)) := by simp only [Matrix.mul_assoc]
    _ = G * ((tensorAction eμ * tensorAction eμ) * rhoAvg a) := by
          rw [← tensorAction_mul_rhoAvg_comm, Matrix.mul_assoc]
    _ = G * tensorAction eμ * rhoAvg a := by
          rw [← map_mul, show eμ * eμ = eμ by simp only [eμ, ← map_mul, centralIdempotent_mul_self],
            Matrix.mul_assoc]

/-! ### `mSumK` in terms of `markedNormSq` -/

private theorem mVal_permTensorMat {s q D : ℕ} (σ : Perm (Fin s)) (a : (Fin s → Fin D) → ℂ)
    (w : (Fin q → Fin D) → ℂ) {M : Fin s → Option (Fin q)} (hM : IsPInj M) :
    mVal (permTensorMat (d := D) σ *ᵥ a) w M = mVal a w (M ∘ ⇑σ) := by
  unfold mVal
  have h1 : ∀ f : Fin s → Fin D, (permTensorMat (d := D) σ *ᵥ a) f = a (f ∘ ⇑σ) := fun f => by
    simp [Matrix.mulVec, dotProduct, permTensorMat_apply]
  simp_rw [h1]
  let eF : (Fin s → Fin D) ≃ (Fin s → Fin D) := Equiv.arrowCongr σ⁻¹ (Equiv.refl _)
  refine Fintype.sum_equiv eF _ _ fun f => ?_
  have heF : eF f = f ∘ ⇑σ := by funext i; simp [eF, Equiv.arrowCongr_apply, Equiv.Perm.inv_def]
  rw [heF]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hL : mLeft M f g ∘ ⇑σ = mLeft (M ∘ ⇑σ) (f ∘ ⇑σ) g := by
    funext i; simp [mLeft]
  have hM' : IsPInj (M ∘ ⇑σ) := fun l l' j hl hl' =>
    σ.injective (hM _ _ _ hl hl')
  have hR : mRight M f g = mRight (M ∘ ⇑σ) (f ∘ ⇑σ) g := by
    funext j
    by_cases h : ∃ l, M l = some j
    · obtain ⟨l, hl⟩ := h
      rw [mRight_of_some hM hl, mRight_of_some hM' (show (M ∘ ⇑σ) (σ⁻¹ l) =
        some j by simpa using hl)]
      simp
    · push Not at h
      rw [mRight_of_not h, mRight_of_not (fun l => show (M ∘ ⇑σ) l ≠ some j from h (σ l))]
  rw [hL, hR]

private theorem mVal_comp_perm_right {s q D : ℕ} (τ : Perm (Fin q)) (a : (Fin s → Fin D) → ℂ)
    (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w) {M : Fin s → Option (Fin q)} (hM : IsPInj M) :
    mVal a w (Option.map τ ∘ M) = mVal a w M := by
  unfold mVal
  refine Finset.sum_congr rfl fun f _ => ?_
  let eG : (Fin q → Fin D) ≃ (Fin q → Fin D) := Equiv.arrowCongr τ⁻¹ (Equiv.refl _)
  refine (Fintype.sum_equiv eG _ _ fun g => ?_)
  have heG : eG g = g ∘ ⇑τ := by funext j; simp [eG, Equiv.arrowCongr_apply, Equiv.Perm.inv_def]
  rw [heG]
  have hM' : IsPInj (Option.map τ ∘ M) := fun l l' j hl hl' => by
    simp only [Function.comp_apply, Option.map_eq_some_iff] at hl hl'
    obtain ⟨j1, h1, rfl⟩ := hl
    obtain ⟨j2, h2, h12⟩ := hl'
    exact hM _ _ _ h1 (τ.injective h12 ▸ h2)
  have hL : mLeft (Option.map τ ∘ M) f g = mLeft M f (g ∘ ⇑τ) := by
    funext i; cases h : M i <;> simp [mLeft, h]
  have hR : mRight (Option.map τ ∘ M) f g ∘ ⇑τ = mRight M f (g ∘ ⇑τ) := by
    funext j
    simp only [Function.comp_apply]
    by_cases h : ∃ l, M l = some j
    · obtain ⟨l, hl⟩ := h
      rw [mRight_of_some hM hl,
        mRight_of_some hM' (show (Option.map τ ∘ M) l = some (τ j) by simp [hl])]
    · push Not at h
      have hnot : ∀ l, (Option.map τ ∘ M) l ≠ some (τ j) := fun l hl => by
        simp only [Function.comp_apply, Option.map_eq_some_iff] at hl
        obtain ⟨j', hj', heq⟩ := hl
        exact h l (τ.injective heq ▸ hj')
      rw [mRight_of_not h, mRight_of_not hnot, Function.comp_apply]
  rw [hL, ← hR, hw τ g, hw τ (mRight (Option.map τ ∘ M) f g)]

private theorem exists_perm_canonM {s q k : ℕ} (hks : k ≤ s) (hkq : k ≤ q)
    {M : Fin s → Option (Fin q)} (hM : IsPInj M) (hMk : (msupp M).card = k) :
    ∃ (σ : Perm (Fin s)) (τ : Perm (Fin q)), Option.map τ ∘ M ∘ ⇑(σ⁻¹) = canonM k hks hkq := by
  set K := msupp M
  have hKcard : K.card = k := hMk
  let eK : Fin k ≃ K := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hKcard])).symm
  let imgF : Fin k → Fin q := fun j =>
    (Option.isSome_iff_exists.1 (mem_msupp.1 (eK j).property)).choose
  have himgF_spec : ∀ j : Fin k, M (eK j).val = some (imgF j) := fun j =>
    (Option.isSome_iff_exists.1 (mem_msupp.1 (eK j).property)).choose_spec
  have himgF_inj : Function.Injective imgF := fun j₁ j₂ h =>
    eK.injective (Subtype.ext (hM _ _ _ (himgF_spec j₁) (h ▸ himgF_spec j₂)))
  set R : Finset (Fin q) := Finset.univ.image imgF
  have hRcard : R.card = k := by
    rw [Finset.card_image_of_injective _ himgF_inj, Finset.card_univ, Fintype.card_fin]
  -- Build `σ : Perm (Fin s)` mapping `K` to `{s - k, …, s - 1}` with `σ (eK j) = ⟨s - k + j, _⟩`
  let Kc : Finset (Fin s) := Finset.univ \ K
  have hKccard : Kc.card = s - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hKcard]
  let eKc : Fin (s - k) ≃ Kc := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hKccard])).symm
  let eS : Fin (s - k) ⊕ Fin k ≃ Fin s :=
    (Equiv.sumCongr eKc eK).trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if h : i ∈ K then Sum.inr ⟨i, h⟩ else
          Sum.inl ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩⟩
        left_inv := fun x => by
          cases x with
          | inl a => have h := (Finset.mem_sdiff.1 a.property).2; simp [h]
          | inr b => simp [b.property]
        right_inv := fun i => by by_cases h : i ∈ K <;> simp [h] }
  let eS2 : Fin (s - k) ⊕ Fin k ≃ Fin s :=
    (Equiv.sumCongr (Equiv.refl _) (finCongr (Nat.sub_sub_self hks)).symm).trans
      (blockEquiv (Nat.sub_le s k))
  let σ : Perm (Fin s) := eS.symm.trans eS2
  -- Build `τ : Perm (Fin q)` mapping `R` to `{0, …, k - 1}` with `τ (imgF j) = ⟨j, _⟩`
  let Rc : Finset (Fin q) := Finset.univ \ R
  have hRccard : Rc.card = q - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hRcard]
  let eRc : Fin (q - k) ≃ Rc := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRccard])).symm
  let eR : Fin k ≃ R := Equiv.ofBijective (fun j => ⟨imgF j,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun j₁ j₂ h => himgF_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy; exact ⟨j, rfl⟩⟩
  let eQ : Fin k ⊕ Fin (q - k) ≃ Fin q :=
    (Equiv.sumCongr eR eRc).trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun y => if h : y ∈ R then Sum.inl ⟨y, h⟩ else
          Sum.inr ⟨y, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩⟩
        left_inv := fun x => by
          cases x with
          | inl a => simp [a.property]
          | inr b => have h := (Finset.mem_sdiff.1 b.property).2; simp [h]
        right_inv := fun y => by by_cases h : y ∈ R <;> simp [h] }
  let τ : Perm (Fin q) := eQ.symm.trans (blockEquiv hkq)
  refine ⟨σ, τ, ?_⟩
  funext i
  simp only [Function.comp_apply]
  by_cases hi : s - k ≤ i.val
  · set j : Fin k := ⟨i.val - (s - k), by omega⟩
    have hi2 : i = eS2 (Sum.inr j) := by
      ext; simp [eS2, blockEquiv, j]; omega
    have hσi : σ⁻¹ i = (eK j).val := by
      change (eS2.symm.trans eS) i = (eK j).val
      rw [hi2]; simp [eS]
    rw [hσi, himgF_spec j, Option.map_some]
    have hτj : τ (imgF j) = ⟨j.val, by omega⟩ := by
      have h1 : imgF j = eQ (Sum.inl j) := rfl
      change blockEquiv hkq (eQ.symm (imgF j)) = ⟨j.val, by omega⟩
      rw [h1, Equiv.symm_apply_apply]
      ext; simp [blockEquiv]
    rw [hτj]
    simp [canonM, hi, j]
  · set l : Fin (s - k) := ⟨i.val, by omega⟩
    have hi2 : i = eS2 (Sum.inl l) := by ext; simp [eS2, blockEquiv, l]
    have hσi : σ⁻¹ i = (eKc l).val := by
      change (eS2.symm.trans eS) i = (eKc l).val
      rw [hi2]; simp [eS]
    have hnot : (eKc l).val ∉ K := (Finset.mem_sdiff.1 (eKc l).property).2
    have hnone : M (eKc l).val = none :=
      Option.not_isSome_iff_eq_none.1 (fun h => hnot (mem_msupp.2 h))
    rw [hσi, hnone, Option.map_none]
    simp [canonM, hi]

private theorem card_pinj_eq (s q k : ℕ) :
    (Finset.univ.filter (fun M : Fin s → Option (Fin q) => IsPInj M ∧ (msupp M).card = k)).card =
      s.descFactorial k * q.choose k := by
  -- Biject with `Σ K ∈ powersetCard k (univ : Finset (Fin s)), (K ↪ Fin q)`
  let S := Finset.univ.filter (fun M : Fin s → Option (Fin q) => IsPInj M ∧ (msupp M).card = k)
  let T := (Finset.univ : Finset (Fin s)).powersetCard k
  have hU : T.biUnion (fun K => S.filter fun M => msupp M = K) = S := by
    ext M; simp only [Finset.mem_biUnion, T, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_filter, S]
    exact ⟨fun ⟨_, _, hM, _⟩ => hM, fun hM => ⟨msupp M, hM.2.2, hM, rfl⟩⟩
  have hdisj : (T : Set (Finset (Fin s))).PairwiseDisjoint (fun K => S.filter fun M => msupp M =
    K) := by
    intro K₁ _ K₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro M h1 h2; exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  change S.card = _
  rw [← hU, Finset.card_biUnion hdisj]
  have hfib : ∀ K ∈ T, (S.filter fun M => msupp M = K).card = q.descFactorial k := by
    intro K hK
    have hKc : K.card = k := (Finset.mem_powersetCard.1 hK).2
    have hcard_emb : Fintype.card (K ↪ Fin q) = q.descFactorial k := by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hKc]
    rw [← hcard_emb]
    symm
    refine Finset.card_bij (fun (e : K ↪ Fin q) _ => fun i : Fin s => if h : i ∈ K then some
      (e ⟨i, h⟩) else none)
      ?_ ?_ ?_
    · intro e _
      have hMpinj : IsPInj (fun i : Fin s => if h : i ∈ K then some (e ⟨i, h⟩) else none) :=
        fun l l' j hl hl' => by
        dsimp only at hl hl'
        split_ifs at hl hl' with h1 h2
        exact congrArg Subtype.val (e.injective (Option.some_injective _ (hl.trans hl'.symm)))
      have hMsupp : msupp (fun i : Fin s => if h : i ∈ K then some (e ⟨i, h⟩) else none) = K := by
        ext i; simp only [mem_msupp]; split_ifs with h <;> simp [h]
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hMpinj, by rw [hMsupp,
        hKc]⟩, hMsupp⟩
    · intro e₁ _ e₂ _ h
      apply Function.Embedding.ext; rintro ⟨i, hi⟩
      have hi' := congrFun h i
      simp only [dite_eq_left hi] at hi'
      exact Option.some_injective _ hi'
    · intro M hM
      have hMsupp : msupp M = K := (Finset.mem_filter.1 hM).2
      have hMpinj : IsPInj M := (Finset.mem_filter.1 (Finset.mem_filter.1 hM).1).2.1
      have hSome : ∀ x : K, (M x.val).isSome :=
          fun x => mem_msupp.1 (by rw [hMsupp]; exact x.property)
      let e : K ↪ Fin q :=
        ⟨fun x : K => (Option.isSome_iff_exists.1 (hSome x)).choose,
          fun x₁ x₂ h => by
            dsimp only at h
            have h1 := (Option.isSome_iff_exists.1 (hSome x₁)).choose_spec
            have h2 := (Option.isSome_iff_exists.1 (hSome x₂)).choose_spec
            rw [← h] at h2
            exact Subtype.ext (hMpinj _ _ _ h1 h2)⟩
      refine ⟨e, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ K
      · simp only [dite_eq_left hi]
        exact (Option.isSome_iff_exists.1 (hSome ⟨i, hi⟩)).choose_spec.symm
      · simp only [dite_eq_right hi]
        exact (Option.not_isSome_iff_eq_none.1 fun hs => hi (by
          rw [← hMsupp]
          exact mem_msupp.2 hs)).symm
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have h1 : s.choose k * q.descFactorial k = s.descFactorial k * q.choose k := by
    have hs := Nat.descFactorial_eq_factorial_mul_choose s k
    have hq := Nat.descFactorial_eq_factorial_mul_choose q k
    have hkf : 0 < k.factorial := Nat.factorial_pos k
    exact Nat.eq_of_mul_eq_mul_left hkf (by
      calc k.factorial * (s.choose k * q.descFactorial k)
          = (k.factorial * s.choose k) * q.descFactorial k := by ring
        _ = s.descFactorial k * (k.factorial * q.choose k) := by rw [← hs, hq]
        _ = k.factorial * (s.descFactorial k * q.choose k) := by ring)
  exact h1

private theorem mSumK_eq_mul_sum_markedNormSq {s q : ℕ} {k : ℕ} (hks : k ≤ s) (hkq : k ≤ q)
    (a : (Fin s → Fin q) → ℂ) (w : (Fin q → Fin q) → ℂ) (hw : IsSymT w) :
    mSumK k a w = ((s.descFactorial k * q.choose k : ℕ) : ℂ) *
      ∑ μ : Nat.Partition (s - k), markedNormSq k hks hkq μ a w := by
  rw [sum_markedNormSq_eq_avg_contractK]
  simp_rw [contractK_normSq]
  -- For every `σ : Perm (Fin s)`, `mSumK k (permTensorMat σ *ᵥ a) w = mSumK k a w`
  have hinv : ∀ σ : Perm (Fin s), mSumK k (permTensorMat (d := q) σ *ᵥ a) w = mSumK k a w := by
    intro σ
    unfold mSumK
    refine Finset.sum_bij (fun M _ => M ∘ ⇑σ) ?_ ?_ ?_ ?_
    · intro M hM
      obtain ⟨-, hMpinj, hMk⟩ := Finset.mem_filter.1 hM
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun l l' j hl hl' =>
        σ.injective (hMpinj _ _ _ hl hl'), ?_⟩
      have hsupp : msupp (M ∘ ⇑σ) = (msupp M).image (⇑(σ⁻¹)) := by
        ext i; simp only [mem_msupp, Function.comp_apply, Finset.mem_image]
        exact ⟨fun h => ⟨σ i, h, by simp⟩, fun ⟨l, hl, he⟩ => by subst he; simpa using hl⟩
      rw [hsupp, Finset.card_image_of_injective _ σ⁻¹.injective, hMk]
    · intro M₁ _ M₂ _ h
      funext i; have := congrFun h (σ⁻¹ i); simpa using this
    · intro M hM
      obtain ⟨-, hMpinj, hMk⟩ := Finset.mem_filter.1 hM
      refine ⟨M ∘ ⇑(σ⁻¹), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun l l' j hl hl' =>
        σ⁻¹.injective (hMpinj _ _ _ hl hl'), ?_⟩, by funext i; simp⟩
      have hsupp : msupp (M ∘ ⇑(σ⁻¹)) = (msupp M).image σ := by
        ext i; simp only [mem_msupp, Function.comp_apply, Finset.mem_image]
        exact ⟨fun h => ⟨σ⁻¹ i, h, by simp⟩, fun ⟨l, hl, he⟩ => by subst he; simpa using hl⟩
      rw [hsupp, Finset.card_image_of_injective _ σ.injective, hMk]
    · intro M hM
      exact mVal_permTensorMat σ a w (Finset.mem_filter.1 hM).2.1
  -- Average `mSumK k a w = mSumK k (permTensorMat σ *ᵥ a) w` over `σ ∈ S_s`
  have havg : mSumK k a w = (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s),
      mSumK k (permTensorMat (d := q) σ *ᵥ a) w := by
    simp_rw [hinv]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)), one_mul]
  rw [havg]
  unfold mSumK
  rw [Finset.sum_comm]
  have hconst : ∀ M ∈ Finset.univ.filter (fun M : Fin s → Option (Fin q) => IsPInj M ∧
    (msupp M).card = k),
      ∑ σ : Perm (Fin s), mVal (permTensorMat (d := q) σ *ᵥ a) w M =
        ∑ σ : Perm (Fin s), mVal (permTensorMat (d := q) σ *ᵥ a) w (canonM k hks hkq) := by
    intro M hM
    obtain ⟨-, hMpinj, hMk⟩ := Finset.mem_filter.1 hM
    obtain ⟨σ0, τ0, hστ⟩ := exists_perm_canonM hks hkq hMpinj hMk
    refine Fintype.sum_equiv (Equiv.mulLeft σ0) _ _ fun σ => ?_
    simp only [Equiv.coe_mulLeft]
    rw [mVal_permTensorMat σ a w hMpinj, mVal_permTensorMat (σ0 * σ) a w (isPInj_canonM k hks hkq),
      ← mVal_comp_perm_right τ0 a w hw (show IsPInj (M ∘ ⇑σ) from fun l l' j hl hl' =>
        σ.injective (hMpinj _ _ _ hl hl'))]
    congr 1
    funext i
    simp only [← hστ, Function.comp_apply, Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_pinj_eq s q k, nsmul_eq_mul]
  ring

/-! ### Rank-`≤ C(q, k)` factorization of symmetrized product tensors -/

/-- A right tensor `w` is a symmetrized product of `q` vectors in `ℂ^D`. -/
@[expose] def IsSymProd {q D : ℕ} (w : (Fin q → Fin D) → ℂ) : Prop :=
  ∃ y : Fin q → Fin D → ℂ, ∀ c : Fin q → Fin D,
    w c = (q.factorial : ℂ)⁻¹ * ∑ τ : Perm (Fin q), ∏ j : Fin q, y j (c (τ j))

theorem isSymT_of_isSymProd {q D : ℕ} {w : (Fin q → Fin D) → ℂ} (hw : IsSymProd w) :
    IsSymT w := by
  obtain ⟨y, hy⟩ := hw
  intro τ0 c
  rw [hy, hy]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ0) _ _ fun τ => by simp

theorem isSymProd_wLow {q d : ℕ} (hqd : q ≤ d) {w : (Fin q → Fin d) → ℂ} (hw : IsSymProd w) :
    IsSymProd (wLow hqd w) := by
  obtain ⟨y, hy⟩ := hw
  exact ⟨fun j a => y j (Fin.castLE hqd a), fun c => hy (Fin.castLE hqd ∘ c)⟩

theorem isSymProd_factor_choose {q D : ℕ} {w : (Fin q → Fin D) → ℂ} (hw : IsSymProd w)
    {k : ℕ} (hkq : k ≤ q) :
    ∃ (u : Fin (q.choose k) → (Fin k → Fin D) → ℂ)
      (v : Fin (q.choose k) → (Fin (q - k) → Fin D) → ℂ),
      ∀ (c : Fin k → Fin D) (gR : Fin (q - k) → Fin D),
        w (joinHead hkq c gR) = ∑ t : Fin (q.choose k), u t c * v t gR := by
  obtain ⟨y, hy⟩ := hw
  set T : Finset (Finset (Fin q)) := (Finset.univ : Finset (Fin q)).powersetCard k
  have hTcard : T.card = q.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let eT : Fin (q.choose k) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,
    hTcard])).symm
  let uA : (A : T) → (Fin k → Fin D) → ℂ := fun A c =>
    (q.factorial : ℂ)⁻¹ * ∑ eA : A.val ≃ Fin k, ∏ j : A.val, y j.val (c (eA j))
  let vA : (A : T) → (Fin (q - k) → Fin D) → ℂ := fun A gR =>
    ∑ eAc : ((Finset.univ \ A.val : Finset (Fin q))) ≃ Fin (q - k),
      ∏ j : (Finset.univ \ A.val : Finset (Fin q)), y j.val (gR (eAc j))
  refine ⟨fun t => uA (eT t), fun t => vA (eT t), fun c gR => ?_⟩
  rw [hy (joinHead hkq c gR)]
  let preimg : Perm (Fin q) → Finset (Fin q) := fun τ => Finset.univ.filter fun j : Fin q =>
    (τ j).val < k
  have hpre_mem : ∀ τ : Perm (Fin q), preimg τ ∈ T := fun τ => by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have heq : preimg τ = (Finset.univ : Finset (Fin k)).image (fun i => τ⁻¹ ⟨i.val,
        by omega⟩) := by
      ext j
      simp only [preimg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨(τ j).val, h⟩, by simp⟩, fun ⟨i, hi⟩ => by subst hi; simp⟩
    rw [heq, Finset.card_image_of_injective _ (fun i₁ i₂ h => Fin.ext (by
      have := congrArg Fin.val (τ⁻¹.injective h); simpa using this)),
      Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to (g := preimg) (t := T) (fun τ _ => hpre_mem τ)]
  rw [Finset.mul_sum]
  rw [Fintype.sum_equiv eT (fun t => uA (eT t) c * vA (eT t) gR) (fun A : T => uA A c *
    vA A gR) (fun _ => rfl)]
  rw [Finset.sum_coe_sort T (fun A => if h : A ∈ T then uA ⟨A, h⟩ c * vA ⟨A, h⟩ gR else 0) |>
    fun _ => (Finset.sum_attach T (fun A => (q.factorial : ℂ)⁻¹ *
      ∑ τ ∈ Finset.univ.filter (fun τ : Perm (Fin q) => preimg τ = A),
        ∏ j : Fin q, y j (joinHead hkq c gR (τ j)))).symm]
  rw [Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [uA, vA, mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  -- Biject `{τ : Perm (Fin q) // preimg τ = A.1}` with `(A.1 ≃ Fin k) × ((univ \ A.1) ≃ Fin
  -- (q - k))`
  let buildPerm : ((A.val ≃ Fin k) × ((Finset.univ \ A.val : Finset (Fin q)) ≃ Fin (q - k))) →
    Perm (Fin q) :=
    fun p =>
      { toFun := fun j => if h : j ∈ A.val then blockEquiv hkq (Sum.inl (p.1 ⟨j, h⟩))
          else blockEquiv hkq (Sum.inr (p.2 ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩⟩))
        invFun := fun i => Sum.elim (fun a => (p.1.symm a).val) (fun b => (p.2.symm b).val)
          ((blockEquiv hkq).symm i)
        left_inv := fun j => by
          by_cases h : j ∈ A.val
          · simp [h]
          · simp [h]
        right_inv := fun i => by
          obtain ⟨s, rfl⟩ := (blockEquiv hkq).surjective i
          cases s with
          | inl a => simp [(p.1.symm a).property]
          | inr b => have hb := (Finset.mem_sdiff.1 (p.2.symm b).property).2; simp [hb] }
  refine (Finset.sum_bij (fun p _ => buildPerm p) ?_ ?_ ?_ ?_).symm
  · intro p _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    ext j
    simp only [preimg, Finset.mem_filter, Finset.mem_univ, true_and, buildPerm, Equiv.coe_fn_mk]
    by_cases h : j ∈ A.val
    · simp [h, blockEquiv]
    · simp only [h, ↓reduceDIte, blockEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right,
        finCongr_apply, Fin.val_cast, Fin.val_natAdd, iff_false]
      omega
  · intro p₁ _ p₂ _ h
    ext x
    · have hx := congrFun (congrArg DFunLike.coe h) x.val
      simp only [buildPerm, Equiv.coe_fn_mk, x.property, ↓reduceDIte] at hx
      exact congrArg Fin.val (Sum.inl.inj ((blockEquiv hkq).injective hx))
    · have hx := congrFun (congrArg DFunLike.coe h) x.val
      have hnot : x.val ∉ A.val := (Finset.mem_sdiff.1 x.property).2
      simp only [buildPerm, Equiv.coe_fn_mk, hnot, ↓reduceDIte] at hx
      exact congrArg Fin.val (Sum.inr.inj ((blockEquiv hkq).injective hx))
  · intro τ hτ
    have hpre : preimg τ = A.val := (Finset.mem_filter.1 hτ).2
    have hmemA : ∀ j : Fin q, j ∈ A.val ↔ (τ j).val < k := fun j => by
      rw [← hpre]; simp [preimg]
    have hAc : A.val.card = k := (Finset.mem_powersetCard.1 A.property).2
    let eA : A.val ≃ Fin k := Equiv.ofBijective (fun j => ⟨(τ j.val).val,
        (hmemA j.val).1 j.property⟩)
      ((Fintype.bijective_iff_injective_and_card _).2
        ⟨fun j₁ j₂ h => by
            dsimp only at h
            have hv : (τ j₁.val).val = (τ j₂.val).val := congrArg (Fin.val : Fin k → ℕ) h
            exact Subtype.ext (τ.injective (Fin.ext hv)),
          by rw [Fintype.card_coe, hAc, Fintype.card_fin]⟩)
    let eAc : (Finset.univ \ A.val : Finset (Fin q)) ≃ Fin (q - k) :=
      Equiv.ofBijective (fun j => ⟨(τ j.val).val - k, by
        have h1 : ¬ (τ j.val).val < k :=
            fun h => (Finset.mem_sdiff.1 j.property).2 ((hmemA j.val).2 h)
        omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).2
        ⟨fun j₁ j₂ h => by
          have h1 : ¬ (τ j₁.val).val < k :=
              fun h' => (Finset.mem_sdiff.1 j₁.property).2 ((hmemA j₁.val).2 h')
          have h2 : ¬ (τ j₂.val).val < k :=
              fun h' => (Finset.mem_sdiff.1 j₂.property).2 ((hmemA j₂.val).2 h')
          have hv := congrArg Fin.val h; simp at hv
          exact Subtype.ext (τ.injective (Fin.ext (by omega))),
          by rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hAc]⟩)
    refine ⟨(eA, eAc), Finset.mem_univ _, ?_⟩
    ext j
    simp only [buildPerm, Equiv.coe_fn_mk]
    by_cases h : j ∈ A.val
    · simp [h, eA, blockEquiv]
    · have h1 : ¬ (τ j).val < k := fun h' => h ((hmemA j).2 h')
      simp [h, eAc, blockEquiv]; omega
  · intro p _
    have hdisj : Disjoint A.val (Finset.univ \ A.val) := Finset.disjoint_sdiff
    have hunion : A.val ∪ (Finset.univ \ A.val) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    conv_rhs => rw [← hunion, Finset.prod_union hdisj]
    rw [← Finset.prod_coe_sort A.val, ← Finset.prod_coe_sort (Finset.univ \ A.val)]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [buildPerm, j.property, joinHead, joinFin]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hnot : j.val ∉ A.val := (Finset.mem_sdiff.1 j.property).2
      simp [buildPerm, hnot, joinHead, joinFin]

/-! ### Vanishing of `sliceWeight J (fullStrip γ)` for illegal `J ⊆ fullStrip γ` -/

theorem sliceWeight_eq_zero_of_not_isLegalRemoval {γ : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hJZ : J ⊆ fullStrip γ) (hnot : ¬ IsLegalRemoval γ J) :
    sliceWeight J (fullStrip γ) = 0 := by
  set Z := fullStrip γ
  -- Every cell in `Z` is the bottom cell of its column: `(γ.colLen c - 1, c)` for `c < γ.rowLen 0`.
  have hZ_bot : ∀ x ∈ Z, x.2 < γ.rowLen 0 ∧ x.1 + 1 = γ.colLen x.2 := by
    intro x hx
    simp only [Z, fullStrip, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have hpos : 0 < γ.colLen c := (YoungDiagram.mem_iff_lt_colLen).1
      ((YoungDiagram.mem_iff_lt_rowLen).2 hc)
    dsimp only
    exact ⟨hc, by omega⟩
  -- Since `J ⊆ Z`, `γ.cells \ J` is automatically downward-closed in columns.
  -- If it were also leftward-closed in rows, it would be a `YoungDiagram` with horizontal
  -- strip `J`!
  have hex : ∃ x ∈ J, (x.1, x.2 + 1) ∈ γ.cells \ J := by
    by_contra hall
    push Not at hall
    apply hnot
    -- Build `η : YoungDiagram` with `η.cells = γ.cells \ J`
    have hlower : IsLowerSet ((γ.cells \ J : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hle hmem
      simp only [Finset.mem_coe, Finset.mem_sdiff, YoungDiagram.mem_cells] at hmem ⊢
      have h1 : (r₂, c₂) ∈ γ := γ.isLowerSet hle hmem.1
      refine ⟨h1, fun hJ2 => ?_⟩
      obtain ⟨hc2, hbot2⟩ := hZ_bot (r₂, c₂) (hJZ hJ2)
      dsimp only at hc2 hbot2
      have hle_r : r₂ ≤ r₁ := hle.1
      have hle_c : c₂ ≤ c₁ := hle.2
      have hlt_c1 : r₁ < γ.colLen c₁ := (YoungDiagram.mem_iff_lt_colLen).1 hmem.1
      have hanti : γ.colLen c₁ ≤ γ.colLen c₂ := γ.colLen_anti c₂ c₁ hle_c
      have hr_eq : r₂ = r₁ := by omega
      subst hr_eq
      rcases eq_or_lt_of_le hle_c with rfl | hlt_c
      · exact hmem.2 hJ2
      · -- Walk right from `c₂` to `c₁` along row `r₂`: first cell outside `J` is `(r₂, c' + 1)`
        have hex' : ∃ c', c₂ ≤ c' ∧ c' < c₁ ∧ (r₂, c') ∈ J ∧ (r₂, c' + 1) ∉ J := by
          have hind : ∀ d : ℕ, c₂ + d ≤ c₁ → (r₂, c₂ + d) ∉ J →
              ∃ c', c₂ ≤ c' ∧ c' < c₂ + d ∧ (r₂, c') ∈ J ∧ (r₂, c' + 1) ∉ J := by
            intro d
            induction d with
            | zero => intro _ h0; exact absurd hJ2 h0
            | succ d ih =>
              intro hd hnot'
              by_cases hm : (r₂, c₂ + d) ∈ J
              · exact ⟨c₂ + d, by omega, by omega, hm, hnot'⟩
              · obtain ⟨c', h1', h2', h3', h4'⟩ := ih (by omega) hm
                exact ⟨c', h1', by omega, h3', h4'⟩
          have heq : c₂ + (c₁ - c₂) = c₁ := by omega
          obtain ⟨c', h1', h2', h3', h4'⟩ :=
            hind (c₁ - c₂) (by omega) (by simpa only [heq] using hmem.2)
          exact ⟨c', h1', by omega, h3', h4'⟩
        obtain ⟨c', hc'1, hc'2, hc'J, hc'not⟩ := hex'
        have hmem_next : (r₂, c' + 1) ∈ γ := γ.isLowerSet (Prod.mk_le_mk.2 ⟨le_rfl,
          by omega⟩) hmem.1
        exact hall (r₂, c') hc'J (Finset.mem_sdiff.2 ⟨(YoungDiagram.mem_cells _).2 hmem_next,
          hc'not⟩)
    let η : YoungDiagram :=
      { cells := γ.cells \ J
        isLowerSet := hlower }
    refine ⟨η, ⟨YoungDiagram.cells_subset_iff.1 Finset.sdiff_subset, ?_⟩, ?_⟩
    · intro x hx y hy hcol
      have hx' : x ∈ J := by
        have hsub : J ⊆ γ.cells := fun z hz => by
          obtain ⟨hc, hbot⟩ := hZ_bot z (hJZ hz)
          exact (YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_colLen).2 (by omega))
        simpa [η, Finset.sdiff_sdiff_eq_self hsub] using hx
      have hy' : y ∈ J := by
        have hsub : J ⊆ γ.cells := fun z hz => by
          obtain ⟨hc, hbot⟩ := hZ_bot z (hJZ hz)
          exact (YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_colLen).2 (by omega))
        simpa [η, Finset.sdiff_sdiff_eq_self hsub] using hy
      have hbx := hZ_bot x (hJZ hx')
      have hby := hZ_bot y (hJZ hy')
      exact Prod.ext (by rw [hcol] at hbx; omega) hcol
    · have hsub : J ⊆ γ.cells := fun z hz => by
        obtain ⟨hc, hbot⟩ := hZ_bot z (hJZ hz)
        exact (YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_colLen).2 (by omega))
      exact (Finset.sdiff_sdiff_eq_self hsub).symm
  obtain ⟨x, hxJ, hy⟩ := hex
  obtain ⟨hyγ, hyJ⟩ := Finset.mem_sdiff.1 hy
  obtain ⟨hxc, hxbot⟩ := hZ_bot x (hJZ hxJ)
  have hy_lt : x.1 < γ.colLen (x.2 + 1) := (YoungDiagram.mem_iff_lt_colLen).1
    ((YoungDiagram.mem_cells _).1 hyγ)
  have hanti : γ.colLen (x.2 + 1) ≤ γ.colLen x.2 := γ.colLen_anti x.2 (x.2 + 1) (Nat.le_succ _)
  have hy_bot : γ.colLen (x.2 + 1) = x.1 + 1 := by omega
  have hy_row : x.2 + 1 < γ.rowLen 0 := by
    have : (0, x.2 + 1) ∈ γ := γ.isLowerSet (Prod.mk_le_mk.2 ⟨Nat.zero_le _, le_rfl⟩)
      ((YoungDiagram.mem_cells _).1 hyγ)
    exact (YoungDiagram.mem_iff_lt_rowLen).1 this
  have hyZ : (x.1, x.2 + 1) ∈ Z := by
    simp only [Z, fullStrip, Finset.mem_image, Finset.mem_range]
    exact ⟨x.2 + 1, hy_row, Prod.ext (by omega) rfl⟩
  have hyZJ : (x.1, x.2 + 1) ∈ Z \ J := Finset.mem_sdiff.2 ⟨hyZ, hyJ⟩
  unfold sliceWeight
  refine Finset.prod_eq_zero hxJ (Finset.prod_eq_zero hyZJ ?_)
  have hc : (boxContent x : ℚ) - (boxContent (x.1, x.2 + 1) : ℚ) = -1 := by
    simp [boxContent]
  rw [hc]; norm_num

/-! ### Helper: `sliceWeight * f^{α₀} / f^{μ_J}` from `sliceWeight_mul_hookDimQ_ratio` -/

theorem sliceWeight_mul_spechtChar_ratio {q s k : ℕ} (hkq : k ≤ q) (hqs : q ≤ s)
    (γ : Nat.Partition s) (α₀ : Nat.Partition (s - q)) (μ : Nat.Partition (s - k))
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 = q)
    (hcol : (YoungDiagram.ofPartition γ).colLen 0 < q)
    (hα₀ : YoungDiagram.ofPartition α₀ = removeDiag (YoungDiagram.ofPartition γ) (fullStrip
      (YoungDiagram.ofPartition γ)))
    {J : Finset (ℕ × ℕ)} (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) (hJk : J.card = k)
    (hμ : YoungDiagram.ofPartition μ = removeDiag (YoungDiagram.ofPartition γ) J) :
    ((sliceWeight J (fullStrip (YoungDiagram.ofPartition γ)) : ℚ) : ℂ) *
        (spechtChar α₀ 1 / spechtChar μ 1) *
        (∏ x ∈ J, ((q : ℂ) - (boxContent x : ℂ))) =
      (((s.descFactorial k : ℕ) : ℂ) / ((s.descFactorial q : ℕ) : ℂ)) *
        (∏ x ∈ fullStrip (YoungDiagram.ofPartition γ), ((q : ℂ) - (boxContent x : ℂ))) := by
  set γd := YoungDiagram.ofPartition γ
  set Z := fullStrip γd
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  have hZcard : Z.card = q := by rw [card_fullStrip, hrow]
  have hZ_leg : IsLegalRemoval γd Z := isLegalRemoval_fullStrip γd
  have hR_Z := sliceWeight_mul_hookDimQ_ratio hrow hcol hZ_leg
  have hR_J := sliceWeight_mul_hookDimQ_ratio hrow hcol hJ
  rw [hγcard, hZcard, ← hα₀] at hR_Z
  rw [hγcard, hJk, ← hμ] at hR_J
  have hswZZ : sliceWeight Z Z = 1 := by simp [sliceWeight]
  rw [hswZZ, one_mul] at hR_Z
  -- Cast `hookDimQ` to `spechtChar _ 1`
  have hhd_cast : ∀ {N : ℕ} (p : Nat.Partition N), ((hookDimQ
    (YoungDiagram.ofPartition p) : ℚ) : ℂ) = spechtChar p 1 := by
    intro N p
    rw [hookDimQ_eq_finrank, spechtChar_one_eq_natCast]; simp
  have hqZ_ne : ∏ x ∈ Z, ((q : ℚ) - (boxContent x : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
    simp only [Z, fullStrip, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have : (0 : ℤ) < (q : ℤ) - boxContent (γd.colLen c - 1, c) := by
      simp only [boxContent]; omega
    exact_mod_cast this.ne'
  have hqJ_ne : ∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
    have hxZ := subset_fullStrip_of_isLegalRemoval hJ hx
    simp only [fullStrip, Finset.mem_image, Finset.mem_range] at hxZ
    obtain ⟨c, hc, rfl⟩ := hxZ
    have : (0 : ℤ) < (q : ℤ) - boxContent (γd.colLen c - 1, c) := by
      simp only [boxContent]; omega
    exact_mod_cast this.ne'
  have hQ_eq : sliceWeight J Z * (hookDimQ (YoungDiagram.ofPartition α₀) / hookDimQ
    (YoungDiagram.ofPartition μ)) *
      (∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ))) =
      (((s.descFactorial k : ℕ) : ℚ) / ((s.descFactorial q : ℕ) : ℚ)) *
        (∏ x ∈ Z, ((q : ℚ) - (boxContent x : ℚ))) := by
    have hfγ : hookDimQ γd ≠ 0 := by
      rw [hookDimQ_eq_finrank]; exact Nat.cast_ne_zero.2 (finrank_spechtSpace_pos γ).ne'
    have hfα : hookDimQ (YoungDiagram.ofPartition α₀) ≠ 0 := by
      rw [hookDimQ_eq_finrank]; exact Nat.cast_ne_zero.2 (finrank_spechtSpace_pos α₀).ne'
    have hfμ : hookDimQ (YoungDiagram.ofPartition μ) ≠ 0 := by
      rw [hookDimQ_eq_finrank]; exact Nat.cast_ne_zero.2 (finrank_spechtSpace_pos μ).ne'
    have hdk : ((s.descFactorial k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2
      (hkq.trans hqs)).ne'
    have hdq : ((s.descFactorial q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2
      (Nat.descFactorial_pos.2 hqs).ne'
    rw [Finset.prod_inv_distrib] at hR_Z hR_J
    have h1 : hookDimQ γd * (∏ x ∈ Z, ((q : ℚ) - (boxContent x : ℚ))) =
        ((s.descFactorial q : ℕ) : ℚ) * hookDimQ (YoungDiagram.ofPartition α₀) := by
      have := congrArg (· * (((s.descFactorial q : ℕ) : ℚ) *
        hookDimQ (YoungDiagram.ofPartition α₀)) *
        (∏ x ∈ Z, ((q : ℚ) - (boxContent x : ℚ)))) hR_Z
      field_simp [hdq, hfα, hqZ_ne] at this ⊢; linarith
    have h2 : sliceWeight J Z * hookDimQ γd * (∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ))) =
        ((s.descFactorial k : ℕ) : ℚ) * hookDimQ (YoungDiagram.ofPartition μ) := by
      have := congrArg (· * (((s.descFactorial k : ℕ) : ℚ) *
        hookDimQ (YoungDiagram.ofPartition μ)) *
        (∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ)))) hR_J
      field_simp [hdk, hfμ, hqJ_ne] at this ⊢; linarith
    field_simp [hfμ, hdq]
    have h3 : hookDimQ γd * (sliceWeight J Z * hookDimQ (YoungDiagram.ofPartition α₀) *
          (∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ))) * ((s.descFactorial q : ℕ) : ℚ)) =
        hookDimQ γd * (((s.descFactorial k : ℕ) : ℚ) * (∏ x ∈ Z, ((q : ℚ) - (boxContent x : ℚ))) *
          hookDimQ (YoungDiagram.ofPartition μ)) := by
      calc hookDimQ γd * (sliceWeight J Z * hookDimQ (YoungDiagram.ofPartition α₀) *
            (∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ))) * ((s.descFactorial q : ℕ) : ℚ))
          = (sliceWeight J Z * hookDimQ γd * (∏ x ∈ J, ((q : ℚ) - (boxContent x : ℚ)))) *
            (((s.descFactorial q : ℕ) : ℚ) * hookDimQ (YoungDiagram.ofPartition α₀)) := by ring
        _ = (((s.descFactorial k : ℕ) : ℚ) * hookDimQ (YoungDiagram.ofPartition μ)) *
            (hookDimQ γd * (∏ x ∈ Z, ((q : ℚ) - (boxContent x : ℚ)))) := by rw [h1, h2]
        _ = hookDimQ γd * (((s.descFactorial k : ℕ) : ℚ) * (∏ x ∈ Z,
          ((q : ℚ) - (boxContent x : ℚ))) *
            hookDimQ (YoungDiagram.ofPartition μ)) := by ring
    exact mul_left_cancel₀ hfγ (by linear_combination h3)
  have hC := congrArg (fun r : ℚ => (r : ℂ)) hQ_eq
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_prod, Rat.cast_sub, Rat.cast_natCast,
    Rat.cast_intCast, hhd_cast] using hC

/-! ### Family 2 (`sharedSchmidt`): Soundness of the shared Schmidt-rank hook budget -/

/-- Trace-contraction identity: tracing `cM = gR` on `contractK k` recovers `contractK q`. -/
private theorem trace_contractK_eq_contractK_full {s q D k : ℕ} (hkq : k ≤ q) (hqs : q ≤ s)
    (a : (Fin s → Fin D) → ℂ) (w : (Fin q → Fin D) → ℂ) (hw : IsSymT w)
    (f0 : Fin (s - q) → Fin D) :
    ∑ cM : Fin (q - k) → Fin D,
      contractK k (hkq.trans hqs) hkq a w
        (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) cM =
      contractK q hqs le_rfl a w f0 (Fin.elim0 ∘ finCongr (Nat.sub_self q)) := by
  unfold contractK
  -- Cyclic shift `rot : Perm (Fin q)` taking `0..q-k-1` to `k..q-1` and `q-k..q-1` to `0..k-1`
  let rot : Perm (Fin q) :=
    (blockEquiv (show q - k ≤ q by omega)).symm.trans
      ((Equiv.sumComm _ _).trans
        ((Equiv.sumCongr (finCongr (by omega)) (Equiv.refl _)).trans (blockEquiv hkq)))
  have hrot_join : ∀ (cM : Fin (q - k) → Fin D) (cR : Fin k → Fin D),
      joinHead hkq cR cM ∘ rot =
        joinFin (show q - k ≤ q by omega) cM (cR ∘ finCongr (by omega)) := by
    intro cM cR; funext j
    obtain ⟨u, rfl⟩ := (blockEquiv (show q - k ≤ q by omega)).surjective j
    cases u with
    | inl a =>
      simp only [Function.comp_apply, rot, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.sumComm_apply, Sum.swap_inl, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        joinHead, joinFin_blockEquiv_inr, joinFin_blockEquiv_inl]
    | inr b =>
      simp only [Function.comp_apply, rot, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.sumComm_apply, Sum.swap_inr, Equiv.sumCongr_apply, Sum.map_inl,
        joinHead, joinFin_blockEquiv_inl, joinFin_blockEquiv_inr]
  have hjoin3 : ∀ (cM : Fin (q - k) → Fin D) (cR : Fin k → Fin D),
      joinTail (hkq.trans hqs) (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr
        (by omega))) cR =
        joinTail hqs f0 (joinFin (show q - k ≤ q by omega) cM (cR ∘ finCongr (by omega))) := by
    intro cM cR; funext i
    by_cases h1 : i.val < s - q
    · rw [joinTail_apply_lt (hkq.trans hqs) _ _ i (by omega), joinTail_apply_lt hqs _ _ i h1]
      have hi : (⟨i.val, by omega⟩ : Fin (s - k)) = blockEquiv (show s - q ≤
        s - k by omega) (Sum.inl ⟨i.val, h1⟩) := by
        ext; simp [blockEquiv]
      rw [hi, joinFin_blockEquiv_inl]
    · by_cases h2 : i.val < s - k
      · rw [joinTail_apply_lt (hkq.trans hqs) _ _ i h2, joinTail_apply_ge hqs _ _ i (by omega)]
        have hi : (⟨i.val, h2⟩ : Fin (s - k)) =
            blockEquiv (show s - q ≤ s - k by omega) (Sum.inr ⟨i.val - (s - q), by omega⟩) := by
          ext; simp [blockEquiv]; omega
        have hj : (⟨i.val - (s - q), by omega⟩ : Fin q) =
            blockEquiv (show q - k ≤ q by omega) (Sum.inl ⟨i.val - (s - q), by omega⟩) := by
          ext; simp [blockEquiv]
        rw [hi, joinFin_blockEquiv_inr, hj, joinFin_blockEquiv_inl]
        rfl
      · rw [joinTail_apply_ge (hkq.trans hqs) _ _ i (by omega),
          joinTail_apply_ge hqs _ _ i (by omega)]
        have hj : (⟨i.val - (s - q), by omega⟩ : Fin q) =
            blockEquiv (show q - k ≤ q by omega) (Sum.inr ⟨i.val - (s - k), by omega⟩) := by
          ext; simp [blockEquiv]; omega
        rw [hj, joinFin_blockEquiv_inr]
        simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk]
  have hRHS : ∑ c : Fin q → Fin D, a (joinTail hqs f0 c) *
        star (w (joinHead le_rfl c (Fin.elim0 ∘ finCongr (Nat.sub_self q)))) =
      ∑ cM : Fin (q - k) → Fin D, ∑ cR : Fin k → Fin D,
        a (joinTail hqs f0 (joinFin (show q - k ≤ q by omega) cM (cR ∘ finCongr (by omega)))) *
          star (w (joinFin (show q - k ≤ q by omega) cM (cR ∘ finCongr (by omega)))) := by
    have h0 : ∀ c : Fin q → Fin D, joinHead le_rfl c (Fin.elim0 ∘ finCongr (Nat.sub_self q)) =
      c := fun c => by
      funext j; rw [joinHead_apply_lt le_rfl c _ j j.isLt]
    simp_rw [h0]
    rw [sum_fin_eq_sum_joinFin (show q - k ≤ q by omega)]
    refine Finset.sum_congr rfl fun cM _ => ?_
    let eR : (Fin k → Fin D) ≃ (Fin (q - (q - k)) → Fin D) :=
      Equiv.arrowCongr (finCongr (by omega : q - (q - k) = k)).symm (Equiv.refl _)
    exact (Fintype.sum_equiv eR _ _ fun cR => rfl).symm
  rw [hRHS]
  refine Finset.sum_congr rfl fun cM _ => Finset.sum_congr rfl fun cR _ => ?_
  rw [hjoin3, ← hw rot, hrot_join]

/-- Full-strip `P`-contraction squared norm equals `mSumK q a w / s^{\underline{q}}`. -/
theorem sharedSchmidt_mSumQ_eq_full {q s : ℕ} (hqs : q ≤ s)
    (γ : Nat.Partition s) (α₀ : Nat.Partition (s - q))
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 = q)
    (hα₀_eq : YoungDiagram.ofPartition α₀ = removeDiag (YoungDiagram.ofPartition γ)
      (fullStrip (YoungDiagram.ofPartition γ)))
    (a : (Fin s → Fin q) → ℂ) (ha : centralProj (d := q) γ *ᵥ a = a)
    (w : (Fin q → Fin q) → ℂ) (hwS : IsSymT w) :
    let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
      symIdemTail (Nat.sub_le s q)
    let elim0q : Fin (q - q) → Fin q := Fin.elim0 ∘ finCongr (Nat.sub_self q)
    (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ f0 : Fin (s - q) → Fin q,
      star (contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d :=
        q) σ *ᵥ a)) w f0 elim0q) *
        contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w f0 elim0q =
    mSumK q a w / ((s.descFactorial q : ℕ) : ℂ) := by
  intro P elim0q
  set γd := YoungDiagram.ofPartition γ
  set Z := fullStrip γd
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  have hmQ := mSumK_eq_mul_sum_markedNormSq hqs le_rfl a w hwS
  rw [Nat.choose_self, mul_one] at hmQ
  have haσ_fix : ∀ σ : Perm (Fin s),
      centralProj (d := q) γ *ᵥ (permTensorMat (d := q) σ *ᵥ a) = permTensorMat (d :=
        q) σ *ᵥ a := by
    intro σ
    have hsingle : permTensorMat (d := q) σ = tensorAction (MonoidAlgebra.single σ 1) := by
      rw [tensorAction_single, one_smul]
    rw [Matrix.mulVec_mulVec, centralProj, hsingle, ← map_mul, ← centralIdempotent_mul_comm,
      map_mul, ← Matrix.mulVec_mulVec, ← hsingle]
    exact congrArg (permTensorMat (d := q) σ *ᵥ ·) ha
  have honly : ∑ μ : Nat.Partition (s - q), markedNormSq q hqs le_rfl μ a w =
      markedNormSq q hqs le_rfl α₀ a w := by
    rw [Finset.sum_eq_single α₀]
    · intro μ _ hμne
      have hnotHor : ¬ IsHorizStripOver (YoungDiagram.ofPartition μ) γd := by
        intro hhor
        apply hμne
        have hS : IsLegalRemoval γd (γd.cells \ (YoungDiagram.ofPartition μ).cells) :=
          ⟨YoungDiagram.ofPartition μ, hhor, rfl⟩
        have hcardS : (γd.cells \ (YoungDiagram.ofPartition μ).cells).card = q := by
          rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hhor.1)]
          have h1 := YoungDiagram.card_ofPartition μ
          simp only [YoungDiagram.card] at h1 hγcard; omega
        have hSeq : γd.cells \ (YoungDiagram.ofPartition μ).cells = Z :=
          eq_fullStrip_of_card_eq hS (by rw [hcardS, hrow])
        have hμeq : YoungDiagram.ofPartition μ = removeDiag γd Z := by
          rw [← removeDiag_eq_of_sdiff hhor hSeq.symm]
        exact ofPartition_injective (hμeq.trans hα₀_eq.symm)
      have hzero_alg : blockLeftAlg (Nat.sub_le s q) (centralIdempotent μ) * centralIdempotent γ *
          symIdemTail (Nat.sub_le s q) = 0 := by
        set E := blockLeftAlg (Nat.sub_le s q) (centralIdempotent μ) * centralIdempotent γ *
          symIdemTail (Nat.sub_le s q)
        have hE_star : starAlg E = E := by
          have hcomm := symIdemTail_mul_comm_blockLeftAlg (Nat.sub_le s q) (centralIdempotent μ)
          have hEe : E = (blockLeftAlg (Nat.sub_le s q) (centralIdempotent μ) *
              symIdemTail (Nat.sub_le s q)) * centralIdempotent γ := by
            simp only [E, mul_assoc, ← centralIdempotent_mul_comm]
          rw [hEe, starAlg_mul, starAlg_mul, starAlg_centralIdempotent, starAlg_symIdemTail,
            starAlg_blockLeftAlg, starAlg_centralIdempotent, hcomm, ← centralIdempotent_mul_comm]
        have hE_idem : E * E = E := by
          simp only [E]
          rw [mul_three_mul_three _ _ _ _ _ _ (centralIdempotent_mul_comm γ _).symm
            (symIdemTail_mul_comm_blockLeftAlg (Nat.sub_le s q) _) (centralIdempotent_mul_comm γ _),
            ← map_mul, centralIdempotent_mul_self, centralIdempotent_mul_self, symIdemTail_mul_self]
        refine eq_zero_of_herm_idem_of_trace_zero E hE_idem hE_star fun ν => ?_
        have hEe : E = (blockLeftAlg (Nat.sub_le s q) (centralIdempotent μ) *
            symIdemTail (Nat.sub_le s q)) * centralIdempotent γ := by
          simp only [E, mul_assoc, ← centralIdempotent_mul_comm]
        rw [hEe, spechtAct_mul, spechtAct_centralIdempotent]
        by_cases hν : γ = ν
        · subst hν; rw [ite_eq_left rfl, one_smul, LinearMap.comp_id,
            trace_blockLeftAlg_centralIdempotent_mul_symIdemTail, ite_eq_right hnotHor]
        · rw [ite_eq_right hν, zero_smul, LinearMap.comp_zero, map_zero]
      unfold markedNormSq
      have hzero_vec : ∀ σ : Perm (Fin s),
          contractK q hqs le_rfl
            (tensorAction (blockLeftAlg (Nat.sub_le s q) (centralIdempotent μ)) *ᵥ
              (permTensorMat (d := q) σ *ᵥ a)) w = 0 := by
        intro σ
        have h1 := (contractK_tensorAction_symIdemTail q hqs le_rfl
          (tensorAction (blockLeftAlg (Nat.sub_le s q) (centralIdempotent μ)) *ᵥ
            (permTensorMat (d := q) σ *ᵥ a)) w hwS).symm
        rw [h1, Matrix.mulVec_mulVec, ← map_mul]
        conv_lhs => rw [← haσ_fix σ]
        rw [Matrix.mulVec_mulVec, centralProj, ← map_mul]
        have hre : symIdemTail (Nat.sub_le s q) * blockLeftAlg (Nat.sub_le s q)
          (centralIdempotent μ) *
            centralIdempotent γ =
            blockLeftAlg (Nat.sub_le s q) (centralIdempotent μ) * centralIdempotent γ *
            symIdemTail (Nat.sub_le s q) := by
          rw [symIdemTail_mul_comm_blockLeftAlg, mul_assoc (blockLeftAlg _ _),
            centralIdempotent_mul_comm, ← mul_assoc]
        rw [hre, hzero_alg, map_zero, Matrix.zero_mulVec]
        funext f0 gR; simp [contractK]
      simp_rw [hzero_vec]
      simp
    · simp
  rw [honly] at hmQ
  have hdq : ((s.descFactorial q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2
    (Nat.descFactorial_pos.2 hqs).ne'
  rw [hmQ, mul_div_cancel_left₀ _ hdq]
  unfold markedNormSq
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun f0 _ => ?_
  have hg0 : (Finset.univ : Finset (Fin (q - q) → Fin q)) = {elim0q} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i; exact absurd i.isLt (by omega)
  rw [hg0, Finset.sum_singleton]
  have hP_eq : contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d :=
    q) σ *ᵥ a)) w f0 elim0q =
      contractK q hqs le_rfl (tensorAction (blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀)) *ᵥ
        (permTensorMat (d := q) σ *ᵥ a)) w f0 elim0q := by
    have h1 := contractK_tensorAction_symIdemTail q hqs le_rfl
      (tensorAction (blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀)) *ᵥ
        (permTensorMat (d := q) σ *ᵥ a)) w hwS
    have h1' := congrFun (congrFun h1 f0) elim0q
    rw [← h1']
    refine congrFun (congrFun (congrArg (fun v => contractK q hqs le_rfl v w) ?_) f0) elim0q
    conv_rhs => rw [Matrix.mulVec_mulVec, ← map_mul, ← haσ_fix σ, Matrix.mulVec_mulVec,
      centralProj, ← map_mul]
    have hre : symIdemTail (Nat.sub_le s q) * blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) *
        centralIdempotent γ = P := by
      simp only [P]
      rw [symIdemTail_mul_comm_blockLeftAlg, mul_assoc (blockLeftAlg _ _),
        centralIdempotent_mul_comm, ← mul_assoc]
    rw [hre]
  rw [hP_eq]

/-- Real-part expansion of `mSumK (n + 2) a w` on the full strip `Z = fullStrip γ`. -/
theorem sharedSchmidt_mSumQ_re {n s : ℕ} (γ : Nat.Partition s)
    (hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hwS : IsSymT w) :
    let q : ℕ := n + 2
    let γd := YoungDiagram.ofPartition γ
    let Z := fullStrip γd
    let c : ℝ := ((n + 1).factorial : ℝ) ^ s
    mSumK q a w =
      (((c⁻¹ * (∏ x ∈ Z, ((q : ℝ) + (boxContent x : ℝ))) *
        ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
          if stripOfDualDiag γd s q (YoungDiagram.ofPartition ν) = Z then
            (eigenW (dualTN a) w μ ν).re else 0 : ℝ) : ℂ)) := by
  intro q γd Z c
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  have hZcard : Z.card = q := by rw [card_fullStrip, hrow]
  have hmQ_ev := mSumK_eq_sum_eigenW_newtonCoeff γ hcol hrow.le a ha w hwS q le_rfl
  have heig_re : ∀ μ ν, eigenW (dualTN a) w μ ν = (((eigenW (dualTN a) w μ ν).re : ℝ) : ℂ) :=
    fun μ ν =>
    Complex.ext rfl (by simp [(Complex.nonneg_iff.1 (eigenW_nonneg (dualTN a) w μ ν)).2])
  rw [hmQ_ev]
  simp only [c, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_sum]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases hE0 : eigenW (dualTN a) w μ ν = 0
  · rw [hE0, Complex.zero_re]; simp
  have hhor : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν) := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_not_horiz _ w hwS h)
  have hνcol : (YoungDiagram.ofPartition ν).colLen 0 ≤ q := by
    by_contra h; exact hE0 (eigenW_eq_zero_of_lt_colLen _ w (by omega))
  have hproj : centralProj (d := q) μ *ᵥ dualTN a ≠ 0 := fun h =>
    hE0 (eigenW_eq_zero_of_proj _ w ν h)
  obtain ⟨γ', hγ'a, hμγ'⟩ := exists_of_centralProj_dualTN_ne_zero a μ hproj
  have hγeq : γ' = γ := by
    by_contra hne; apply hγ'a
    rw [← ha, Matrix.mulVec_mulVec, centralProj, centralProj, ← map_mul,
      centralIdempotent_mul_of_ne hne, map_zero, Matrix.zero_mulVec]
  rw [hγeq] at hμγ'
  have hSleg := stripOfDualDiag_isLegalRemoval hγcard hcol hrow.le (hμγ' ▸ hhor) hνcol
  set S := stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)
  by_cases hSZ : S = Z
  · rw [ite_eq_left hSZ]
    conv_lhs => rw [heig_re μ ν]
    have hnc : ((newtonCoeff q q S : ℚ) : ℂ) = ∏ x ∈ Z, ((q : ℂ) + (boxContent x : ℂ)) := by
      rw [hSZ]; unfold newtonCoeff
      rw [ite_eq_left (by omega : q ≤ Z.card), show Z.card - q = 0 by omega]
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, zero_add, Finset.sum_range_one,
        Nat.sub_zero, pow_zero, Nat.choose_self, mul_one, one_mul, hZcard]
      push_cast
      exact Finset.prod_congr rfl fun x _ => by ring
    rw [hnc]; ring
  · rw [ite_eq_right hSZ, Complex.ofReal_zero, mul_zero]
    have hlt : S.card < q := by
      have hle' := card_le_rowLen_of_isLegalRemoval hSleg
      rw [hrow] at hle'
      exact lt_of_le_of_ne hle' fun hcard => hSZ (eq_fullStrip_of_card_eq hSleg (by rw [hcard,
        hrow]))
    have hnc : newtonCoeff q q S = 0 := by
      unfold newtonCoeff; rw [ite_eq_right (by omega : ¬ q ≤ S.card)]
    rw [hnc, Rat.cast_zero, mul_zero]

/-- Per-subset trace identity for `sharedSchmidt_nonneg`: contracting the middle `q - k` coordinates
of `e_{μ_J} * P` yields `(w(J, Z) / C(q, k))` times the full `q`-contraction of `P`. -/
theorem sharedSchmidt_trace_term {q s k : ℕ} (hkle : k ≤ q) (hqs : q ≤ s)
    (γ : Nat.Partition s) (α₀ : Nat.Partition (s - q)) (μ : Nat.Partition (s - k))
    (hhorZ : IsHorizStripOver (YoungDiagram.ofPartition α₀) (YoungDiagram.ofPartition γ))
    (hα₀μ : YoungDiagram.ofPartition α₀ ≤ YoungDiagram.ofPartition μ)
    (hμγ : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition γ)
    (a : (Fin s → Fin q) → ℂ) (w : (Fin q → Fin q) → ℂ) (hwS : IsSymT w)
    (σ : Perm (Fin s)) (f0 : Fin (s - q) → Fin q) :
    let hks : k ≤ s := hkle.trans hqs
    let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
      symIdemTail (Nat.sub_le s q)
    let eμ := blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ)
    let elim0q : Fin (q - q) → Fin q := Fin.elim0 ∘ finCongr (Nat.sub_self q)
    ∑ cM : Fin (q - k) → Fin q,
        contractK k hks hkle (tensorAction (eμ * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w
          (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) cM =
      (((sliceWeight ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition μ).cells)
          ((YoungDiagram.ofPartition γ).cells \ (YoungDiagram.ofPartition α₀).cells) /
        ((q.choose k : ℕ) : ℚ) : ℚ) : ℂ)) *
        contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w f0 elim0q := by
  intro hks P eμ elim0q
  rw [trace_contractK_eq_contractK_full hkle hqs _ w hwS f0]
  have hP_left : contractK q hqs le_rfl (tensorAction (eμ * P) *ᵥ (permTensorMat (d :=
    q) σ *ᵥ a)) w =
      contractK q hqs le_rfl (tensorAction (P * eμ * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w := by
    have h1 := (contractK_tensorAction_symIdemTail q hqs le_rfl
      (tensorAction (eμ * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w hwS).symm
    rw [h1, Matrix.mulVec_mulVec, ← map_mul]
    congr 3
    have hcomm_α₀ : blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * eμ =
        eμ * blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) := by
      simp only [eμ]
      rw [← blockLeftAlg_comp (show s - q ≤ s - k by omega) (Nat.sub_le s k),
        ← map_mul, ← map_mul, centralIdempotent_mul_comm]
    have hα₀_P : blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * P = P := by
      simp only [P, ← mul_assoc, ← map_mul, centralIdempotent_mul_self]
    have hγ_P : centralIdempotent γ * P = P := by
      simp only [P]
      rw [← mul_assoc, ← mul_assoc, ← centralIdempotent_mul_comm γ,
        mul_assoc (blockLeftAlg _ _), centralIdempotent_mul_self]
    have hsym_comm : symIdemTail (Nat.sub_le s q) *
        (blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ) = P := by
      simp only [P]
      rw [← mul_assoc, symIdemTail_mul_comm_blockLeftAlg,
        mul_assoc (blockLeftAlg _ _), centralIdempotent_mul_comm γ, ← mul_assoc]
    calc symIdemTail (Nat.sub_le s q) * (eμ * P)
        = symIdemTail (Nat.sub_le s q) * (eμ * (blockLeftAlg (Nat.sub_le s q)
          (centralIdempotent α₀) *
          (centralIdempotent γ * P))) := by rw [hγ_P, hα₀_P]
      _ = symIdemTail (Nat.sub_le s q) * ((blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) *
          centralIdempotent γ) * (eμ * P)) := by
          rw [← mul_assoc eμ, ← hcomm_α₀, mul_assoc (blockLeftAlg _ _),
            ← mul_assoc eμ, centralIdempotent_mul_comm γ, mul_assoc, mul_assoc]
      _ = (symIdemTail (Nat.sub_le s q) * (blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) *
          centralIdempotent γ)) * (eμ * P) := by rw [← mul_assoc]
      _ = P * eμ * P := by rw [hsym_comm, ← mul_assoc]
  rw [hP_left]
  have hslice := pieri_slice_alg_id_tail (show s - q ≤ s - k by omega) (Nat.sub_le s k)
    α₀ μ γ hhorZ hα₀μ hμγ
  have hsub1 : s - (s - q) = q := Nat.sub_sub_self hqs
  have hsub2 : s - (s - k) = k := Nat.sub_sub_self hks
  rw [hsub1, hsub2] at hslice
  change contractK q hqs le_rfl (tensorAction (P * eμ * P) *ᵥ (permTensorMat (d :=
    q) σ *ᵥ a)) w f0 elim0q = _
  rw [show P * eμ * P = _ • P by simpa only [P, eμ, mul_assoc] using hslice]
  rw [map_smul, Matrix.smul_mulVec]
  simp only [contractK, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum]

/-- Orthogonality of distinct `centralIdempotent μ` contractions in `L²`. -/
theorem contractK_blockLeft_orth {q s k : ℕ} (hks : k ≤ s) (hkq : k ≤ q)
    {μ₁ μ₂ : Nat.Partition (s - k)} (hμne : μ₁ ≠ μ₂)
    (P : MonoidAlgebra ℂ (Perm (Fin s)))
    (v0 : (Fin s → Fin q) → ℂ) (w : (Fin q → Fin q) → ℂ) (gR : Fin (q - k) → Fin q) :
    ∑ fL : Fin (s - k) → Fin q,
        star (contractK k hks hkq (tensorAction (blockLeftAlg (Nat.sub_le s k)
          (centralIdempotent μ₁) * P) *ᵥ v0) w fL gR) *
          contractK k hks hkq (tensorAction (blockLeftAlg (Nat.sub_le s k)
            (centralIdempotent μ₂) * P) *ᵥ v0) w fL gR = 0 := by
  set v : (Fin (s - k) → Fin q) → ℂ := fun fL => contractK k hks hkq (tensorAction P *ᵥ v0) w fL gR
  have h1 : (fun fL => contractK k hks hkq
      (tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ₁) * P) *ᵥ v0) w fL gR) =
      centralProj (d := q) μ₁ *ᵥ v := by
    funext fL
    rw [map_mul, ← Matrix.mulVec_mulVec]
    exact contractK_tensorAction_blockLeftAlg k hks hkq (centralIdempotent μ₁) _ w fL gR
  have h2 : (fun fL => contractK k hks hkq
      (tensorAction (blockLeftAlg (Nat.sub_le s k) (centralIdempotent μ₂) * P) *ᵥ v0) w fL gR) =
      centralProj (d := q) μ₂ *ᵥ v := by
    funext fL
    rw [map_mul, ← Matrix.mulVec_mulVec]
    exact contractK_tensorAction_blockLeftAlg k hks hkq (centralIdempotent μ₂) _ w fL gR
  change star (fun fL => _) ⬝ᵥ (fun fL => _) = 0
  rw [h1, h2, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    centralProj_isHermitian _, centralProj, centralProj, ← map_mul,
    centralIdempotent_mul_of_ne hμne, map_zero, Matrix.vecMul_zero, zero_dotProduct]

open scoped Classical in
private theorem shared_schmidt_trace {n s : ℕ} (γ : Nat.Partition s)
    (a : (Fin s → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    {k : ℕ} (hkq : k < n + 2) :
    let q : ℕ := n + 2
    let Z := fullStrip (YoungDiagram.ofPartition γ)
    let S_wt : ℝ := ∑ J ∈ Z.powersetCard k,
      (sliceWeight J Z : ℝ) * Real.sqrt (∏ x ∈ J, ((q : ℝ) - (boxContent x : ℝ)))
    let γd := YoungDiagram.ofPartition γ
    ∀ (hrow : γd.rowLen 0 = n + 2),
    ∀ (_hwS : IsSymT w),
    ∀ (hZcard : Z.card = q),
    ∀ (_hZleg : IsLegalRemoval γd Z),
    ∀ (hqs : q ≤ s),
    ∀ (hks : k ≤ s),
    ∀ (hkle : k ≤ q),
    let α₀d := removeDiag γd Z
    ∀ (hα₀card : α₀d.card = s - q),
    let α₀ : Nat.Partition (s - q) := α₀d.toPartition hα₀card
    ∀ (_hα₀_eq : YoungDiagram.ofPartition α₀ = α₀d),
    let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
      symIdemTail (Nat.sub_le s q)
    ∀ (_hhorZ : IsHorizStripOver (YoungDiagram.ofPartition α₀) γd),
    let L := (Z.powersetCard k).filter (fun J => IsLegalRemoval γd J)
    ∀ (hμJ_card : ∀ J ∈ L, (removeDiag γd J).card = s - k),
    let μOf : (J : Finset (ℕ × ℕ)) → J ∈ L → Nat.Partition (s - k) :=
      fun J hJ => (removeDiag γd J).toPartition (hμJ_card J hJ)
    ∀ (_hμOf_eq : ∀ J (hJ : J ∈ L), YoungDiagram.ofPartition (μOf J hJ) = removeDiag γd J),
    let βJ : Finset (ℕ × ℕ) → ℂ := fun J =>
      ((Real.sqrt (∏ x ∈ J, ((q : ℝ) - (boxContent x : ℝ))) : ℝ) : ℂ)
    let eOf : (J : Finset (ℕ × ℕ)) → J ∈ L → MonoidAlgebra ℂ (Perm (Fin s)) :=
      fun J hJ => blockLeftAlg (Nat.sub_le s k) (centralIdempotent (μOf J hJ))
    let M : Perm (Fin s) → (Fin (s - q) → Fin q) → (Fin (q - k) → Fin q) → (Fin (q - k) →
      Fin q) → ℂ :=
      fun σ f0 cM gR =>
        ∑ J ∈ L.attach, βJ J.val *
          contractK k hks hkle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
              q) σ *ᵥ a)) w
            (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) gR
    let elim0q : Fin (q - q) → Fin q := Fin.elim0 ∘ finCongr (Nat.sub_self q)
    ∀ σ f0,
    ∑ cM, M σ f0 cM cM =
      (((S_wt / ((q.choose k : ℕ) : ℝ) : ℝ) : ℂ)) *
        contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w f0 elim0q := by
  classical
  intro q Z S_wt γd hrow hwS hZcard hZleg hqs hks hkle α₀d hα₀card α₀ hα₀_eq P hhorZ L hμJ_card
    μOf hμOf_eq βJ eOf M elim0q σ f0
  simp only [M]
  rw [Finset.sum_comm]
  have hJterm : ∀ J : {J // J ∈ L},
      ∑ cM : Fin (q - k) → Fin q, βJ J.val *
        contractK k hks hkle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
            q) σ *ᵥ a)) w
          (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) cM =
      βJ J.val * ((sliceWeight J.val Z / ((q.choose k : ℕ) : ℚ) : ℚ) : ℂ) *
        contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w f0 elim0q := by
    intro J
    have hα₀μ : YoungDiagram.ofPartition α₀ ≤ YoungDiagram.ofPartition (μOf J.val J.property) := by
      rw [hα₀_eq, hμOf_eq J.val J.property, ← YoungDiagram.cells_subset_iff, removeDiag_cells hZleg,
        removeDiag_cells (Finset.mem_filter.1 J.property).2]
      exact Finset.sdiff_subset_sdiff (Subset.refl _) (Finset.mem_powersetCard.1
        (Finset.mem_filter.1 J.property).1).1
    have hμγ : YoungDiagram.ofPartition (μOf J.val J.property) ≤ γd := by
      rw [hμOf_eq J.val J.property]; exact (isHorizStripOver_removeDiag
          (Finset.mem_filter.1 J.property).2).1
    have hsd1 : γd.cells \ (YoungDiagram.ofPartition (μOf J.val J.property)).cells = J.val := by
      rw [hμOf_eq J.val J.property]; exact sdiff_removeDiag_cells (Finset.mem_filter.1 J.property).2
    have hsd2 : γd.cells \ (YoungDiagram.ofPartition α₀).cells = Z := by
      rw [hα₀_eq]; exact sdiff_removeDiag_cells hZleg
    rw [← Finset.mul_sum, sharedSchmidt_trace_term hkle hqs γ α₀
      (μOf J.val J.property) hhorZ hα₀μ hμγ a w hwS σ f0]
    simp only [γd] at hsd1 hsd2
    rw [hsd1, hsd2]
    simp only [P, elim0q, mul_assoc]
  simp_rw [hJterm, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_attach L (fun J => βJ J * ((sliceWeight J Z / ((q.choose k : ℕ) : ℚ) : ℚ) : ℂ))]
  have hsum_L : ∑ J ∈ L, βJ J * ((sliceWeight J Z / ((q.choose k : ℕ) : ℚ) : ℚ) : ℂ) =
      ∑ J ∈ Z.powersetCard k, βJ J * ((sliceWeight J Z / ((q.choose k : ℕ) : ℚ) : ℚ) : ℂ) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun J hJ hJnot => ?_
    have hnot : ¬ IsLegalRemoval γd J := fun h => hJnot (Finset.mem_filter.2 ⟨hJ, h⟩)
    rw [sliceWeight_eq_zero_of_not_isLegalRemoval (Finset.mem_powersetCard.1 hJ).1 hnot, zero_div]
    simp
  rw [hsum_L]
  simp only [S_wt, βJ, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Rat.cast_div, Rat.cast_natCast, Complex.ofReal_ratCast]
  ring

open scoped Classical in
private theorem shared_schmidt_hilbert_schmidt_norm {n s : ℕ} (γ : Nat.Partition s)
    (a : (Fin s → Fin (n + 2)) → ℂ) (w : (Fin (n + 2) → Fin (n + 2)) → ℂ)
    {k : ℕ} (hkq : k < n + 2) :
    let q : ℕ := n + 2
    let Z := fullStrip (YoungDiagram.ofPartition γ)
    let γd := YoungDiagram.ofPartition γ
    ∀ (hrow : γd.rowLen 0 = n + 2),
    ∀ (hZcard : Z.card = q),
    ∀ (hqs : q ≤ s),
    ∀ (hks : k ≤ s),
    ∀ (hkle : k ≤ q),
    let α₀d := removeDiag γd Z
    ∀ (hα₀card : α₀d.card = s - q),
    let α₀ : Nat.Partition (s - q) := α₀d.toPartition hα₀card
    let P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
      symIdemTail (Nat.sub_le s q)
    let L := (Z.powersetCard k).filter (fun J => IsLegalRemoval γd J)
    ∀ (hμJ_card : ∀ J ∈ L, (removeDiag γd J).card = s - k),
    let μOf : (J : Finset (ℕ × ℕ)) → J ∈ L → Nat.Partition (s - k) :=
      fun J hJ => (removeDiag γd J).toPartition (hμJ_card J hJ)
    ∀ (_hμOf_inj : ∀ J₁ (h₁ : J₁ ∈ L) J₂ (h₂ : J₂ ∈ L), μOf J₁ h₁ = μOf J₂ h₂ → J₁ = J₂),
    ∀ (_hqmc_pos : ∀ x ∈ Z, (0 : ℝ) < (q : ℝ) - (boxContent x : ℝ)),
    let βJ : Finset (ℕ × ℕ) → ℂ := fun J =>
      ((Real.sqrt (∏ x ∈ J, ((q : ℝ) - (boxContent x : ℝ))) : ℝ) : ℂ)
    let eOf : (J : Finset (ℕ × ℕ)) → J ∈ L → MonoidAlgebra ℂ (Perm (Fin s)) :=
      fun J hJ => blockLeftAlg (Nat.sub_le s k) (centralIdempotent (μOf J hJ))
    let M : Perm (Fin s) → (Fin (s - q) → Fin q) → (Fin (q - k) → Fin q) → (Fin (q - k) →
      Fin q) → ℂ :=
      fun σ f0 cM gR =>
        ∑ J ∈ L.attach, βJ J.val *
          contractK k hks hkle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
              q) σ *ᵥ a)) w
            (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) gR
    ∀ σ : Perm (Fin s),
    ∑ f0 : Fin (s - q) → Fin q, ∑ cM : Fin (q - k) → Fin q, ∑ gR : Fin (q - k) → Fin q,
      star (M σ f0 cM gR) * M σ f0 cM gR =
    ∑ J ∈ L.attach, ((∏ x ∈ J.val, ((q : ℝ) - (boxContent x : ℝ)) : ℝ) : ℂ) *
      ∑ fL : Fin (s - k) → Fin q, ∑ gR : Fin (q - k) → Fin q,
        star (contractK k hks hkle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
          q) σ *ᵥ a)) w fL gR) *
          contractK k hks hkle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
            q) σ *ᵥ a)) w fL gR := by
  classical
  intro q Z γd hrow hZcard hqs hks hkle α₀d hα₀card α₀ P L hμJ_card μOf hμOf_inj hqmc_pos βJ
    eOf M σ
  have hrecomb : ∀ F : (Fin (s - k) → Fin q) → ℂ,
      ∑ f0 : Fin (s - q) → Fin q, ∑ cM : Fin (q - k) → Fin q,
        F (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) =
      ∑ fL : Fin (s - k) → Fin q, F fL := fun F => by
    rw [sum_fin_eq_sum_joinFin (show s - q ≤ s - k by omega) F]
    refine Finset.sum_congr rfl fun f0 _ => ?_
    let eM : (Fin (q - k) → Fin q) ≃ (Fin ((s - k) - (s - q)) → Fin q) :=
      Equiv.arrowCongr (finCongr (by omega : (s - k) - (s - q) = q - k)).symm (Equiv.refl _)
    exact Fintype.sum_equiv eM _ _ fun _ => rfl
  simp_rw [M]
  rw [hrecomb (fun fL => ∑ gR : Fin (q - k) → Fin q,
    star (∑ J ∈ L.attach, βJ J.val * contractK k hks hkle
        (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR) *
      (∑ J ∈ L.attach, βJ J.val * contractK k hks hkle
        (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR))]
  rw [Finset.sum_comm]
  have horth : ∀ gR : Fin (q - k) → Fin q,
      ∑ fL : Fin (s - k) → Fin q,
        star (∑ J ∈ L.attach, βJ J.val * contractK k hks hkle
            (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR) *
          (∑ J ∈ L.attach, βJ J.val * contractK k hks hkle
            (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR) =
      ∑ J ∈ L.attach, (star (βJ J.val) * βJ J.val) *
        ∑ fL : Fin (s - k) → Fin q,
          star (contractK k hks hkle (tensorAction (eOf J.val J.property *
              P) *ᵥ (permTensorMat (d :=
            q) σ *ᵥ a)) w fL gR) *
            contractK k hks hkle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
              q) σ *ᵥ a)) w fL gR := by
    intro gR
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J₁ _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single J₁]
    · refine Finset.sum_congr rfl fun fL _ => by rw [star_mul']; ring
    · intro J₂ _ hJne
      have hμne : μOf J₁.val J₁.property ≠ μOf J₂.val J₂.property := fun h =>
        hJne (Subtype.ext (hμOf_inj J₁.val J₁.property J₂.val J₂.property h).symm)
      have hdot := contractK_blockLeft_orth hks hkle hμne P (permTensorMat (d := q) σ *ᵥ a) w gR
      have hfact : ∑ fL : Fin (s - k) → Fin q,
          star (βJ J₁.val * contractK k hks hkle (tensorAction (eOf J₁.val J₁.property *
            P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR) *
            (βJ J₂.val * contractK k hks hkle (tensorAction (eOf J₂.val J₂.property *
              P) *ᵥ (permTensorMat (d := q) σ *ᵥ a)) w fL gR) =
          (star (βJ J₁.val) * βJ J₂.val) * ∑ fL : Fin (s - k) → Fin q,
            star (contractK k hks hkle (tensorAction (eOf J₁.val J₁.property *
                P) *ᵥ (permTensorMat (d :=
              q) σ *ᵥ a)) w fL gR) *
              contractK k hks hkle (tensorAction (eOf J₂.val J₂.property *
                  P) *ᵥ (permTensorMat (d :=
                q) σ *ᵥ a)) w fL gR := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun fL _ => by rw [star_mul']; ring
      rw [hfact, hdot, mul_zero]
    · simp
  simp_rw [horth]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have hnn : 0 ≤ ∏ x ∈ J.val, ((q : ℝ) - (boxContent x : ℝ)) :=
    Finset.prod_nonneg fun x hx => (hqmc_pos x ((Finset.mem_powersetCard.1
      (Finset.mem_filter.1 J.property).1).1 hx)).le
  simp only [βJ, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hnn]

/-- Core complex inequality for `sharedSchmidt_nonneg` (Steps 1–4): relates `mSumK q a w` to
`mSumK k a w`. -/
private theorem sharedSchmidt_ineq_C {n s : ℕ} (γ : Nat.Partition s)
    (hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymProd w)
    {k : ℕ} (hkq : k < n + 2) :
    let q : ℕ := n + 2
    let Z := fullStrip (YoungDiagram.ofPartition γ)
    let S_wt : ℝ := ∑ J ∈ Z.powersetCard k,
      (sliceWeight J Z : ℝ) * Real.sqrt (∏ x ∈ J, ((q : ℝ) - (boxContent x : ℝ)))
    (((S_wt / ((q.choose k : ℕ) : ℝ) : ℝ) : ℂ) ^ 2) *
      (mSumK q a w / ((s.descFactorial q : ℕ) : ℂ)) ≤
    (((s.descFactorial k : ℕ) : ℂ) / ((s.descFactorial q : ℕ) : ℂ)) *
      (∏ x ∈ Z, ((q : ℂ) - (boxContent x : ℂ))) *
      (mSumK k a w / (((s.descFactorial k * q.choose k : ℕ) : ℂ))) := by
  classical
  intro q Z S_wt
  set γd := YoungDiagram.ofPartition γ
  have hwS : IsSymT w := isSymT_of_isSymProd hw
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  have hZcard : Z.card = q := by rw [card_fullStrip, hrow]
  have hZleg : IsLegalRemoval γd Z := isLegalRemoval_fullStrip γd
  have hqs : q ≤ s := by have := removeDiag_card hZleg; omega
  have hks : k ≤ s := by omega
  have hkle : k ≤ q := hkq.le
  let α₀d := removeDiag γd Z
  have hα₀card : α₀d.card = s - q := by
    have := removeDiag_card hZleg; change α₀d.card + Z.card = γd.card at this; omega
  set α₀ : Nat.Partition (s - q) := α₀d.toPartition hα₀card
  have hα₀_eq : YoungDiagram.ofPartition α₀ = α₀d := YoungDiagram.ofPartition_toPartition hα₀card
  set P := blockLeftAlg (Nat.sub_le s q) (centralIdempotent α₀) * centralIdempotent γ *
    symIdemTail (Nat.sub_le s q)
  have hhorZ : IsHorizStripOver (YoungDiagram.ofPartition α₀) γd := by
    rw [hα₀_eq]; exact isHorizStripOver_removeDiag hZleg
  set L := (Z.powersetCard k).filter (fun J => IsLegalRemoval γd J)
  have hμJ_card : ∀ J ∈ L, (removeDiag γd J).card = s - k := fun J hJ => by
    have h1 := removeDiag_card (Finset.mem_filter.1 hJ).2
    have h2 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hJ).1).2
    omega
  let μOf : (J : Finset (ℕ × ℕ)) → J ∈ L → Nat.Partition (s - k) :=
    fun J hJ => (removeDiag γd J).toPartition (hμJ_card J hJ)
  have hμOf_eq : ∀ J (hJ : J ∈ L), YoungDiagram.ofPartition (μOf J hJ) = removeDiag γd J :=
    fun J hJ => YoungDiagram.ofPartition_toPartition (hμJ_card J hJ)
  have hμOf_inj : ∀ J₁ (h₁ : J₁ ∈ L) J₂ (h₂ : J₂ ∈ L), μOf J₁ h₁ = μOf J₂ h₂ → J₁ = J₂ := by
    intro J₁ h₁ J₂ h₂ heq
    have h1 := congrArg YoungDiagram.ofPartition heq
    rw [hμOf_eq J₁ h₁, hμOf_eq J₂ h₂] at h1
    rw [← sdiff_removeDiag_cells (Finset.mem_filter.1 h₁).2,
      ← sdiff_removeDiag_cells (Finset.mem_filter.1 h₂).2, h1]
  have hqmc_pos : ∀ x ∈ Z, (0 : ℝ) < (q : ℝ) - (boxContent x : ℝ) := by
    intro x hx
    simp only [Z, fullStrip, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have hc' : c < q := by simp only [q, ← hrow]; exact hc
    have hcp : 0 < γd.colLen c := (YoungDiagram.mem_iff_lt_colLen).1
      ((YoungDiagram.mem_iff_lt_rowLen).2 hc)
    have : (0 : ℤ) < (q : ℤ) - boxContent (γd.colLen c - 1, c) := by
      simp only [boxContent]; omega
    exact_mod_cast this
  obtain ⟨uW, vW, hw_fac⟩ := isSymProd_factor_choose hw hkle
  let βJ : Finset (ℕ × ℕ) → ℂ := fun J =>
    ((Real.sqrt (∏ x ∈ J, ((q : ℝ) - (boxContent x : ℝ))) : ℝ) : ℂ)
  let eOf : (J : Finset (ℕ × ℕ)) → J ∈ L → MonoidAlgebra ℂ (Perm (Fin s)) :=
    fun J hJ => blockLeftAlg (Nat.sub_le s k) (centralIdempotent (μOf J hJ))
  let M : Perm (Fin s) → (Fin (s - q) → Fin q) → (Fin (q - k) → Fin q) → (Fin (q - k) → Fin q) →
    ℂ :=
    fun σ f0 cM gR =>
      ∑ J ∈ L.attach, βJ J.val *
        contractK k hks hkle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
            q) σ *ᵥ a)) w
          (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) gR
  -- Step 1: Rank `≤ C(q, k)` bound on each `(σ, f0)`
  have hM_rank : ∀ σ f0,
      star (∑ cM, M σ f0 cM cM) * (∑ cM, M σ f0 cM cM) ≤
        ((q.choose k : ℕ) : ℂ) * ∑ cM, ∑ gR, star (M σ f0 cM gR) * M σ f0 cM gR := by
    intro σ f0
    let U : Fin (q.choose k) → (Fin (q - k) → Fin q) → ℂ := fun t cM =>
      ∑ J ∈ L.attach, βJ J.val * ∑ c : Fin k → Fin q,
        (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d := q) σ *ᵥ a))
          (joinTail hks (joinFin (show s - q ≤ s - k by omega) f0 (cM ∘ finCongr (by omega))) c) *
          star (uW t c)
    refine HD7.trace_sq_le_rank_mul_hs U (fun t gR => star (vW t gR)) (M σ f0) fun cM gR => ?_
    simp only [M, U, contractK, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hw_fac c gR, star_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [star_mul']; ring
  -- Step 2: Trace of `M σ f0`
  let elim0q : Fin (q - q) → Fin q := Fin.elim0 ∘ finCongr (Nat.sub_self q)
  have hM_tr : ∀ σ f0,
      ∑ cM, M σ f0 cM cM =
        (((S_wt / ((q.choose k : ℕ) : ℝ) : ℝ) : ℂ)) *
          contractK q hqs le_rfl (tensorAction P *ᵥ (permTensorMat (d :=
            q) σ *ᵥ a)) w f0 elim0q :=
    shared_schmidt_trace γ a w hkq hrow hwS hZcard hZleg hqs hks hkle hα₀card hα₀_eq hhorZ
      hμJ_card hμOf_eq
  -- Step 3: HS norm squared of `M σ f0`
  have hM_hs : ∀ σ : Perm (Fin s),
      ∑ f0 : Fin (s - q) → Fin q, ∑ cM : Fin (q - k) → Fin q, ∑ gR : Fin (q - k) → Fin q,
        star (M σ f0 cM gR) * M σ f0 cM gR =
      ∑ J ∈ L.attach, ((∏ x ∈ J.val, ((q : ℝ) - (boxContent x : ℝ)) : ℝ) : ℂ) *
        ∑ fL : Fin (s - k) → Fin q, ∑ gR : Fin (q - k) → Fin q,
          star (contractK k hks hkle (tensorAction (eOf J.val J.property *
              P) *ᵥ (permTensorMat (d :=
            q) σ *ᵥ a)) w fL gR) *
            contractK k hks hkle (tensorAction (eOf J.val J.property * P) *ᵥ (permTensorMat (d :=
              q) σ *ᵥ a)) w fL gR :=
    shared_schmidt_hilbert_schmidt_norm γ a w hkq hrow hZcard hqs hks hkle hα₀card hμJ_card
      hμOf_inj hqmc_pos
  -- Step 4: Combine rank bound, `avg_perm_contractK_pieriTail_eq`, and
  -- `sliceWeight_mul_spechtChar_ratio`
  have hsum : (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ f0 : Fin (s - q) → Fin q,
        star (∑ cM, M σ f0 cM cM) * (∑ cM, M σ f0 cM cM) ≤
      ((q.choose k : ℕ) : ℂ) * ((s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ f0 : Fin (s - q) →
        Fin q,
        ∑ cM, ∑ gR, star (M σ f0 cM gR) * M σ f0 cM gR) := by
    have hs0 : (0 : ℂ) ≤ (s.factorial : ℂ)⁻¹ := by
      rw [show ((s.factorial : ℂ)⁻¹) = ((((s.factorial : ℝ)⁻¹) : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.2 (inv_nonneg.2 (Nat.cast_nonneg _))
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun f0 _ => hM_rank σ f0
  have hLHS_eq : (s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s), ∑ f0 : Fin (s - q) → Fin q,
        star (∑ cM, M σ f0 cM cM) * (∑ cM, M σ f0 cM cM) =
      (((S_wt / ((q.choose k : ℕ) : ℝ) : ℝ) : ℂ) ^ 2) *
        (mSumK q a w / ((s.descFactorial q : ℕ) : ℂ)) := by
    rw [← sharedSchmidt_mSumQ_eq_full hqs γ α₀ hrow hα₀_eq a ha w hwS]
    simp_rw [hM_tr]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f0 _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
  have hRHS_eq : ((q.choose k : ℕ) : ℂ) * ((s.factorial : ℂ)⁻¹ * ∑ σ : Perm (Fin s),
        ∑ f0 : Fin (s - q) → Fin q, ∑ cM, ∑ gR, star (M σ f0 cM gR) * M σ f0 cM gR) =
      (((s.descFactorial k : ℕ) : ℂ) / ((s.descFactorial q : ℕ) : ℂ)) *
        (∏ x ∈ Z, ((q : ℂ) - (boxContent x : ℂ))) *
        ∑ J ∈ L.attach, markedNormSq k hks hkle (μOf J.val J.property) a w := by
    simp_rw [hM_hs]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hα₀μ : YoungDiagram.ofPartition α₀ ≤ YoungDiagram.ofPartition (μOf J.val J.property) := by
      rw [hα₀_eq, hμOf_eq J.val J.property, ← YoungDiagram.cells_subset_iff, removeDiag_cells hZleg,
        removeDiag_cells (Finset.mem_filter.1 J.property).2]
      exact Finset.sdiff_subset_sdiff (Subset.refl _) (Finset.mem_powersetCard.1
        (Finset.mem_filter.1 J.property).1).1
    have hμγ : YoungDiagram.ofPartition (μOf J.val J.property) ≤ γd := by
      rw [hμOf_eq J.val J.property]; exact (isHorizStripOver_removeDiag
          (Finset.mem_filter.1 J.property).2).1
    have havg := avg_perm_contractK_pieriTail_eq hkle hqs α₀
      (μOf J.val J.property) γ hhorZ hα₀μ hμγ a ha w hwS
    have hsd1 : γd.cells \ (YoungDiagram.ofPartition (μOf J.val J.property)).cells = J.val := by
      rw [hμOf_eq J.val J.property]; exact sdiff_removeDiag_cells (Finset.mem_filter.1 J.property).2
    have hsd2 : γd.cells \ (YoungDiagram.ofPartition α₀).cells = Z := by
      rw [hα₀_eq]; exact sdiff_removeDiag_cells hZleg
    rw [hsd1, hsd2] at havg
    rw [← Finset.mul_sum, mul_left_comm (s.factorial : ℂ)⁻¹, havg]
    have hratio := sliceWeight_mul_spechtChar_ratio hkle hqs γ α₀ (μOf J.val J.property) hrow hcol
      hα₀_eq (Finset.mem_filter.1 J.property).2
      (Finset.mem_powersetCard.1 (Finset.mem_filter.1 J.property).1).2 (hμOf_eq J.val J.property)
    have hck : ((q.choose k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hkle).ne'
    have hprodC : ((∏ x ∈ J.val, ((q : ℝ) - (boxContent x : ℝ)) : ℝ) : ℂ) =
        ∏ x ∈ J.val, ((q : ℂ) - (boxContent x : ℂ)) := by simp
    rw [hprodC, Rat.cast_div, Rat.cast_natCast]
    calc ((q.choose k : ℕ) : ℂ) * ((∏ x ∈ J.val, ((q : ℂ) - (boxContent x : ℂ))) *
          ((((sliceWeight J.val Z : ℚ) : ℂ) / ((q.choose k : ℕ) : ℂ) *
            (spechtChar α₀ 1 / spechtChar (μOf J.val J.property) 1)) *
              markedNormSq k hks hkle (μOf J.val J.property) a w))
        = (((sliceWeight J.val Z : ℚ) : ℂ) * (spechtChar α₀ 1 / spechtChar (μOf J.val J.property) 1)
            *
            (∏ x ∈ J.val, ((q : ℂ) - (boxContent x : ℂ)))) *
          markedNormSq k hks hkle (μOf J.val J.property) a w := by field_simp [hck]
      _ = (((s.descFactorial k : ℕ) : ℂ) / ((s.descFactorial q : ℕ) : ℂ)) *
            (∏ x ∈ Z, ((q : ℂ) - (boxContent x : ℂ))) *
            markedNormSq k hks hkle (μOf J.val J.property) a w := by rw [hratio]
  have hRHS_mSumK :
      ∑ J ∈ L.attach, markedNormSq k hks hkle (μOf J.val J.property) a w ≤
        mSumK k a w / (((s.descFactorial k * q.choose k : ℕ) : ℂ)) := by
    have hmK := mSumK_eq_mul_sum_markedNormSq hks hkle a w hwS
    have hden : ((s.descFactorial k * q.choose k : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.descFactorial_pos.2 hks) (Nat.choose_pos hkle)).ne'
    rw [hmK, mul_div_cancel_left₀ _ hden]
    have hinj : Function.Injective (fun J : {J // J ∈ L} => μOf J.val J.property) := fun J₁ J₂ h =>
      Subtype.ext (hμOf_inj J₁.val J₁.property J₂.val J₂.property h)
    rw [← Finset.sum_image (f := fun μ => markedNormSq k hks hkle μ a w)
      (g := fun J : {J // J ∈ L} => μOf J.val J.property) (fun _ _ _ _ h => hinj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun μ _ _ => markedNormSq_nonneg k hks hkle μ a w
  rw [hLHS_eq, hRHS_eq] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left hRHS_mSumK ?_)
  have h1 : (0 : ℝ) ≤ ((s.descFactorial k : ℕ) : ℝ) / ((s.descFactorial q : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ ∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ)) :=
    Finset.prod_nonneg fun x hx => (hqmc_pos x hx).le
  have h3 : (0 : ℂ) ≤ ((((s.descFactorial k : ℕ) : ℝ) / ((s.descFactorial q : ℕ) : ℝ) *
      ∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ)) : ℝ) : ℂ) := Complex.zero_le_real.2 (mul_nonneg h1 h2)
  simpa using h3

/-- **Family 2 (`sharedSchmidt`) soundness**:
for `γ ⊢ s` with `γ.colLen 0 < q`, `γ.rowLen 0 = q` (`q = n + 2`), `centralProj γ *ᵥ a = a`,
`IsSymProd w`, and `1 ≤ k < q`, the mixed-sector expectation of `productPriceCol q γ
(.sharedSchmidt k)`
is nonnegative. -/
theorem sharedSchmidt_nonneg {n s : ℕ} (γ : Nat.Partition s)
    (hcol : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hrow : (YoungDiagram.ofPartition γ).rowLen 0 = n + 2)
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymProd w)
    {k : ℕ} (_hk1 : 1 ≤ k) (hkq : k < n + 2) :
    0 ≤ ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
      (eigenW (dualTN a) w μ ν).re *
        productPriceCol (n + 2) (YoungDiagram.ofPartition γ) (.sharedSchmidt k)
          (stripOfDualDiag (YoungDiagram.ofPartition γ) s (n +
            2) (YoungDiagram.ofPartition ν)) := by
  classical
  let q : ℕ := n + 2
  set γd := YoungDiagram.ofPartition γ
  set Z := fullStrip γd
  have hwS : IsSymT w := isSymT_of_isSymProd hw
  have hγcard : γd.card = s := YoungDiagram.card_ofPartition γ
  have hZcard : Z.card = q := by rw [card_fullStrip, hrow]
  have hZleg : IsLegalRemoval γd Z := isLegalRemoval_fullStrip γd
  have hqs : q ≤ s := by have := removeDiag_card hZleg; omega
  have hks : k ≤ s := by omega
  have hkle : k ≤ q := hkq.le
  have hqmc_pos : ∀ x ∈ Z, (0 : ℝ) < (q : ℝ) - (boxContent x : ℝ) := by
    intro x hx
    simp only [Z, fullStrip, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have hc' : c < q := by simp only [q, ← hrow]; exact hc
    have hcp : 0 < γd.colLen c := (YoungDiagram.mem_iff_lt_colLen).1
      ((YoungDiagram.mem_iff_lt_rowLen).2 hc)
    have : (0 : ℤ) < (q : ℤ) - boxContent (γd.colLen c - 1, c) := by
      simp only [boxContent]; omega
    exact_mod_cast this
  set S_wt : ℝ := ∑ J ∈ Z.powersetCard k,
    (sliceWeight J Z : ℝ) * Real.sqrt (∏ x ∈ J, ((q : ℝ) - (boxContent x : ℝ)))
  have hineq_C := sharedSchmidt_ineq_C γ hcol hrow a ha w hw hkq
  set c : ℝ := ((n + 1).factorial : ℝ) ^ s
  have hc_pos : 0 < c := pow_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) _
  set sumZ : ℝ := ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
    if stripOfDualDiag γd s q (YoungDiagram.ofPartition ν) =
      Z then (eigenW (dualTN a) w μ ν).re else 0
  set sumK : ℝ := ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
    (eigenW (dualTN a) w μ ν).re *
      (newtonCoeff q k (stripOfDualDiag γd s q (YoungDiagram.ofPartition ν)) : ℝ)
  have hmQ_re : mSumK q a w = (((c⁻¹ * (∏ x ∈ Z, ((q : ℝ) + (boxContent x : ℝ))) *
    sumZ : ℝ) : ℂ)) :=
    sharedSchmidt_mSumQ_re γ hcol hrow a ha w hwS
  have hmK_re : mSumK k a w = (((c⁻¹ * sumK : ℝ) : ℂ)) := by
    rw [mSumK_eq_sum_eigenW_newtonCoeff γ hcol hrow.le a ha w hwS k hkle]
    simp only [c, sumK, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast,
      Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have heig : eigenW (dualTN a) w μ ν = (((eigenW (dualTN a) w μ ν).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [(Complex.nonneg_iff.1 (eigenW_nonneg (dualTN a) w μ ν)).2])
    conv_lhs => rw [heig]
    rw [Complex.ofReal_ratCast]
  have hreal' :
      (S_wt / ((q.choose k : ℕ) : ℝ)) ^ 2 *
        (c⁻¹ * (∏ x ∈ Z, ((q : ℝ) + (boxContent x : ℝ))) * sumZ / ((s.descFactorial q : ℕ) : ℝ)) ≤
      (((s.descFactorial k : ℕ) : ℝ) / ((s.descFactorial q : ℕ) : ℝ)) *
        (∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ))) *
        (c⁻¹ * sumK / (((s.descFactorial k * q.choose k : ℕ) : ℝ))) := by
    have hreal := (Complex.nonneg_iff.1 (sub_nonneg.2 hineq_C)).1
    rw [hmQ_re, hmK_re] at hreal
    have hprod_re : (∏ x ∈ Z, ((q : ℂ) - (boxContent x : ℂ))) =
        (((∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ)) : ℝ) : ℂ)) := by simp
    rw [hprod_re] at hreal
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re] at hreal
    linarith
  have hdk_pos : (0 : ℝ) < ((s.descFactorial k : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.descFactorial_pos.2 hks)
  have hdq_pos : (0 : ℝ) < ((s.descFactorial q : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.descFactorial_pos.2 hqs)
  have hck_pos : (0 : ℝ) < ((q.choose k : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkle)
  have hqmc_prod_pos : (0 : ℝ) < ∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ)) := Finset.prod_pos hqmc_pos
  set fac : ℝ := c⁻¹ * (∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ))) /
    (((s.descFactorial q : ℕ) : ℝ) * ((q.choose k : ℕ) : ℝ))
  have hfac_pos : 0 < fac := by positivity
  have hgain_eq : sharedSchmidtGain q k Z =
      ((∏ x ∈ Z, ((q : ℝ) + (boxContent x : ℝ))) / (∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ)))) *
        (S_wt ^ 2 / ((q.choose k : ℕ) : ℝ)) := by
    simp only [sharedSchmidtGain, Finset.prod_div_distrib]
    change (_ / _) / _ * S_wt ^ 2 = _
    ring
  have hgoal_mul : fac * (sharedSchmidtGain q k Z * sumZ) ≤ fac * sumK := by
    have hL_eq : fac * (sharedSchmidtGain q k Z * sumZ) =
        (S_wt / ((q.choose k : ℕ) : ℝ)) ^ 2 *
          (c⁻¹ * (∏ x ∈ Z, ((q : ℝ) + (boxContent x : ℝ))) *
            sumZ / ((s.descFactorial q : ℕ) : ℝ)) := by
      rw [hgain_eq]
      simp only [fac]
      field_simp [hc_pos.ne', hdq_pos.ne', hck_pos.ne', hqmc_prod_pos.ne']
    have hR_eq : fac * sumK =
        (((s.descFactorial k : ℕ) : ℝ) / ((s.descFactorial q : ℕ) : ℝ)) *
          (∏ x ∈ Z, ((q : ℝ) - (boxContent x : ℝ))) *
          (c⁻¹ * sumK / (((s.descFactorial k * q.choose k : ℕ) : ℝ))) := by
      simp only [fac, Nat.cast_mul]
      field_simp [hc_pos.ne', hdk_pos.ne', hdq_pos.ne', hck_pos.ne']
    rw [hL_eq, hR_eq]
    exact hreal'
  have hle := le_of_mul_le_mul_left hgoal_mul hfac_pos
  have hdiff : ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
      (eigenW (dualTN a) w μ ν).re *
        productPriceCol q γd (.sharedSchmidt k) (stripOfDualDiag γd s q
          (YoungDiagram.ofPartition ν)) =
      sumK - sharedSchmidtGain q k Z * sumZ := by
    have hterm : ∀ μ ν, (eigenW (dualTN a) w μ ν).re *
        productPriceCol q γd (.sharedSchmidt k) (stripOfDualDiag γd s q
          (YoungDiagram.ofPartition ν)) =
        (eigenW (dualTN a) w μ ν).re * (newtonCoeff q k (stripOfDualDiag γd s q
          (YoungDiagram.ofPartition ν)) : ℝ) -
        sharedSchmidtGain q k Z *
          if stripOfDualDiag γd s q (YoungDiagram.ofPartition ν) =
            Z then (eigenW (dualTN a) w μ ν).re else 0 := by
      intro μ ν
      simp only [productPriceCol]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hdiff]
  linarith

end ContractionAndSharedSchmidt

/-! ## Section 3C: `U(q)`-Schur diagonalization, coherent branching, and marked contractions -/

section DualSchurAndMultiplicityOne

open scoped ComplexOrder

theorem blockPerm_one {a N : ℕ} (ha : a ≤ N) :
    blockPerm ha (1 : Perm (Fin a)) (1 : Perm (Fin (N - a))) = 1 := by
  ext i; simp [blockPerm, Equiv.permCongr_apply]

theorem blockPerm_mul {a N : ℕ} (ha : a ≤ N)
    (σ₁ σ₂ : Perm (Fin a)) (τ₁ τ₂ : Perm (Fin (N - a))) :
    blockPerm ha σ₁ τ₁ * blockPerm ha σ₂ τ₂ = blockPerm ha (σ₁ * σ₂) (τ₁ * τ₂) := by
  ext i
  obtain ⟨s, rfl⟩ := (blockEquiv ha).surjective i
  cases s with
  | inl x => simp [blockPerm, Perm.mul_apply, Equiv.permCongr_apply]
  | inr y => simp [blockPerm, Perm.mul_apply, Equiv.permCongr_apply]

theorem spechtAct_one {N : ℕ} (p : Nat.Partition N) :
    spechtAct p (1 : MonoidAlgebra ℂ (Perm (Fin N))) = LinearMap.id := by
  rw [← sum_centralIdempotent, spechtAct_sum]
  simp_rw [spechtAct_centralIdempotent]
  simp

theorem sum_centralProj_eq_one {N d : ℕ} :
    ∑ p : Nat.Partition N, centralProj (d := d) p = 1 := by
  simp_rw [centralProj]
  rw [← map_sum, sum_centralIdempotent, map_one]

private theorem card_compDiag (γ : YoungDiagram) {s n : ℕ}
    (hγcol : γ.colLen 0 ≤ n + 2) (hγcard : γ.card = s) :
    (compDiag γ s (n + 2)).card = s * (n + 1) := by
  have hle : ∀ i ∈ range (n + 2), γ.rowLen (n + 1 - i) ≤ s := fun i _ => hγcard ▸ rowLen_le_card γ _
  have hsum : ∑ i ∈ range (n + 2), γ.rowLen (n + 1 - i) = s := by
    have href : ∑ i ∈ range (n + 2), γ.rowLen (n + 1 - i) = ∑ i ∈ range (n + 2), γ.rowLen i :=
      Finset.sum_range_reflect (fun i => γ.rowLen i) (n + 2)
    rw [href, ← hγcard]
    exact (YoungAux.card_eq_sum_rowLen γ hγcol).symm
  rw [YoungAux.card_eq_sum_rowLen (compDiag γ s (n + 2)) (compDiag_colLen_le γ s (n + 2))]
  have hrow : ∀ i ∈ range (n + 2), (compDiag γ s (n + 2)).rowLen i = s - γ.rowLen (n + 1 - i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [compDiag_rowLen, compRows, ite_eq_left hi']
    rfl
  rw [Finset.sum_congr rfl hrow]
  have hadd : (∑ i ∈ range (n + 2), (s - γ.rowLen (n + 1 - i))) + ∑ i ∈ range (n + 2),
    γ.rowLen (n + 1 - i) =
      ∑ i ∈ range (n + 2), s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hle i hi)
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hadd
  have hmul : (n + 2) * s = s * (n + 1) + s := by ring
  omega

/-- **Schur's lemma on `youngIdempotent p`**: any matrix `Q` on `(ℂ^d)^{⊗ N}` commuting with
`U^{⊗ N}` for all unitary `U ∈ U(d)` compresses to a scalar on `E_p = tensorAction
(youngIdempotent p)`. -/
private theorem youngIdempotent_mul_commU_mul_youngIdempotent_eq_smul {N d : ℕ}
    (p : Nat.Partition N) (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d)
    (Q : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hQ : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * Q =
        Q * tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ))) :
    ∃ μ : ℂ, tensorAction (d := d) (youngIdempotent p) * Q *
        tensorAction (d := d) (youngIdempotent p) =
      μ • tensorAction (d := d) (youngIdempotent p) := by
  set E := tensorAction (d := d) (youngIdempotent p) with hEdef
  set v0 := hwVec p d hcol with hv0def
  set f0 := hwFill p d hcol with hf0def
  set T := E * Q with hTdef
  set e : (Fin N → Fin d) → ℂ := Pi.single f0 1 with hedef
  have hEE : E * E = E := by rw [hEdef, ← map_mul, youngIdempotent_mul_self]
  have hET : E * T = T := by rw [hTdef, ← Matrix.mul_assoc, hEE]
  have hcolumn : ∀ (A : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (f : Fin N → Fin d),
      (A *ᵥ e) f = A f f0 := by
    intro A f
    simp [hedef, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hv0 : v0 = E *ᵥ e := by funext f; rw [hcolumn]; rfl
  have hEX : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      E * tensorMat (fun _ : Fin N => M) = tensorMat (fun _ : Fin N => M) * E :=
    fun M => tensorAction_mul_tensorMat _ M
  have hcommU : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * T =
        T * tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) := by
    intro U
    rw [hTdef, ← Matrix.mul_assoc, ← hEX, Matrix.mul_assoc, hQ U, ← Matrix.mul_assoc]
  have hcomm := tensorMat_mul_comm_of_unitary T hcommU
  have hPi := mul_weightProj_comm_of_tensorMat T hcomm (fillContent f0)
  have hPiv : weightProj (fillContent f0) *ᵥ v0 = v0 := by
    rw [hv0def, ← youngWeightMat_mulVec_single_hwFill p d hcol, youngWeightMat,
      Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ← tensorAction_mul_weightProj_comm, Matrix.mul_assoc,
      weightProj_mul_self]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, T *ᵥ v0 = μ • v0 := by
    obtain ⟨c, hc⟩ := exists_youngWeightMat_mulVec_eq_smul_hwVec p d hcol (T *ᵥ v0)
    refine ⟨c, ?_⟩
    calc T *ᵥ v0 = (E * T * weightProj (fillContent f0)) *ᵥ v0 := by
          conv_rhs => rw [← Matrix.mulVec_mulVec, hPiv, hET]
      _ = (E * weightProj (fillContent f0) * T) *ᵥ v0 := by
          rw [Matrix.mul_assoc, hPi, ← Matrix.mul_assoc]
      _ = youngWeightMat (d := d) p (fillContent (hwFill p d hcol)) *ᵥ (T *ᵥ v0) := by
          rw [youngWeightMat, Matrix.mulVec_mulVec]
      _ = c • v0 := hc
  refine ⟨μ, ?_⟩
  set R := T - μ • (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) with hRdef
  have hRv : R *ᵥ v0 = 0 := by
    rw [hRdef, Matrix.sub_mulVec, hμ, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hRcomm : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      R * tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) =
        tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * R := by
    intro U
    rw [hRdef, Matrix.sub_mul, Matrix.mul_sub, ← hcommU U, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  have hN : ∀ f (M : Matrix (Fin d) (Fin d) ℂ),
      ∑ h, (R * E) f h * tensorMat (fun _ : Fin N => M) h f0 = 0 := by
    intro f M
    have hC : ∀ B : Matrix (Fin d) (Fin d) ℂ,
        ∑ a, ∑ b, Matrix.of (fun a b => if b = f0 then (R * E) f a else 0) a b *
          tensorMat (fun _ : Fin N => B) a b =
        ∑ h, (R * E) f h * tensorMat (fun _ : Fin N => B) h f0 := by
      intro B
      simp only [Matrix.of_apply, ite_mul, zero_mul]
      exact sum_sum_ite_eq_right (fun a b => (R * E) f a * tensorMat (fun _ : Fin N => B) a b) f0
    rw [← hC]
    refine tensorPoly_eq_zero_of_unitary _ (fun U hU => ?_) M
    rw [hC]
    set X := tensorMat (fun _ : Fin N => U)
    have h1 : ∑ h, (R * E) f h * X h f0 = ((R * E * X) *ᵥ e) f := by
      rw [hcolumn, Matrix.mul_apply]
    have h2 : (R * E * X) *ᵥ e = 0 := by
      have hX := hRcomm ⟨U, hU⟩
      have hEX' := hEX U
      simp only at hX
      rw [Matrix.mul_assoc, hEX', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hv0,
        Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec, hRv, Matrix.mulVec_zero]
    rw [h1, h2, Pi.zero_apply]
  have hNA := mul_tensorAction_rowSym_eq_zero p hcol (R * E) hN
  rw [Matrix.mul_assoc, tensorAction_youngIdempotent_mul_rowSym, Matrix.mul_smul] at hNA
  have hcard : (#(YoungTab.rowStab (tabCell p)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (YoungTab.one_mem_rowStab _))
  have hRE : R * E = 0 := (smul_eq_zero.1 hNA).resolve_left hcard
  rw [hRdef, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at hRE
  exact hRE

/-- A filling with too many small entries has a repeated entry in some column. -/
private theorem column_collision_of_row_count_lt {N d : ℕ}
    (p₁ : Nat.Partition N) (f : Fin N → Fin d) (k : ℕ)
    (hlt : ∑ r ∈ range (k + 1), (YoungDiagram.ofPartition p₁).rowLen r <
      #(univ.filter fun i : Fin N => (f i : ℕ) ≤ k)) :
    ∃ i j : Fin N, i ≠ j ∧ YoungTab.colOf (tabCell p₁) i =
      YoungTab.colOf (tabCell p₁) j ∧ f i = f j := by
  by_contra hno
  push Not at hno
  -- For every column `c`, at most `min(colLen c, k + 1)` cells have `(f i : ℕ) ≤ k`
  have hcol_part : #(univ.filter fun i : Fin N => (f i : ℕ) ≤ k) =
      ∑ c ∈ range ((YoungDiagram.ofPartition p₁).rowLen 0),
        #(univ.filter fun i : Fin N => YoungTab.colOf (tabCell p₁) i = c ∧ (f i : ℕ) ≤
          k) := by
    have h1 : (univ.filter fun i : Fin N => (f i : ℕ) ≤ k) =
        (range ((YoungDiagram.ofPartition p₁).rowLen 0)).biUnion fun c =>
          univ.filter fun i : Fin N => YoungTab.colOf (tabCell p₁) i = c ∧ (f i : ℕ) ≤ k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      exact ⟨fun hi => ⟨YoungTab.colOf (tabCell p₁) i, by
          have := image_colOf_tabCell p₁
          have hm : YoungTab.colOf (tabCell p₁) i ∈ univ.image (YoungTab.colOf
            (tabCell p₁)) :=
            Finset.mem_image_of_mem _ (Finset.mem_univ i)
          rw [this, Finset.mem_range] at hm; exact hm, rfl, hi⟩,
        fun ⟨_, _, _, hi⟩ => hi⟩
    rw [h1, Finset.card_biUnion]
    intro c₁ _ c₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro i hi1 hi2
    exact hne ((Finset.mem_filter.1 hi1).2.1.symm.trans (Finset.mem_filter.1 hi2).2.1)
  have hcol_le : ∀ c ∈ range ((YoungDiagram.ofPartition p₁).rowLen 0),
      #(univ.filter fun i : Fin N => YoungTab.colOf (tabCell p₁) i = c ∧ (f i : ℕ) ≤ k) ≤
        min ((YoungDiagram.ofPartition p₁).colLen c) (k + 1) := by
    intro c _
    rw [le_min_iff]
    constructor
    · calc #(univ.filter fun i : Fin N => YoungTab.colOf (tabCell p₁) i = c ∧ (f i : ℕ) ≤ k)
          ≤ #(univ.filter fun i : Fin N => YoungTab.colOf (tabCell p₁) i = c) :=
            Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.mem_filter.1 hi).2.1⟩
        _ = Fintype.card {a : Fin N // YoungTab.colOf (tabCell p₁) a = c} :=
          (Fintype.card_subtype _).symm
        _ = (YoungDiagram.ofPartition p₁).colLen c := by
            rw [← Fintype.card_congr (colCellEquiv p₁ c), Fintype.card_fin]
    · let S := univ.filter fun i : Fin N => YoungTab.colOf (tabCell p₁) i = c ∧ (f i : ℕ) ≤ k
      have hinj : Set.InjOn (fun i : Fin N => (f i : ℕ)) (S : Set (Fin N)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        by_contra hne
        exact hno i₁ i₂ hne ((Finset.mem_filter.1 hi₁).2.1.trans
          (Finset.mem_filter.1 hi₂).2.1.symm)
          (Fin.ext heq)
      have hsub : S.image (fun i : Fin N => (f i : ℕ)) ⊆ range (k + 1) := by
        intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hi).2.2)
      calc S.card = (S.image (fun i : Fin N => (f i : ℕ))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (range (k + 1)).card := Finset.card_le_card hsub
        _ = k + 1 := Finset.card_range _
  have hsum_min : ∑ c ∈ range ((YoungDiagram.ofPartition p₁).rowLen 0),
        min ((YoungDiagram.ofPartition p₁).colLen c) (k + 1) =
      ∑ r ∈ range (k + 1), (YoungDiagram.ofPartition p₁).rowLen r := by
    have hcells1 : #((YoungDiagram.ofPartition p₁).cells.filter fun x : ℕ × ℕ => x.1 ≤ k) =
        ∑ c ∈ range ((YoungDiagram.ofPartition p₁).rowLen 0),
          min ((YoungDiagram.ofPartition p₁).colLen c) (k + 1) := by
      have hu : ((YoungDiagram.ofPartition p₁).cells.filter fun x : ℕ × ℕ => x.1 ≤ k) =
          (range ((YoungDiagram.ofPartition p₁).rowLen 0)).biUnion fun c =>
            (range (min ((YoungDiagram.ofPartition p₁).colLen c) (k +
              1))).image fun r => (r, c) := by
        ext ⟨r, c⟩
        simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_image, Prod.mk.injEq, lt_min_iff]
        constructor
        · rintro ⟨hmem, hr⟩
          have hc0 : c < (YoungDiagram.ofPartition p₁).rowLen 0 :=
            lt_of_lt_of_le ((YoungDiagram.mem_iff_lt_rowLen).1 hmem)
              ((YoungDiagram.ofPartition p₁).rowLen_anti 0 r (Nat.zero_le _))
          exact ⟨c, hc0, r, ⟨(YoungDiagram.mem_iff_lt_colLen).1 hmem, by omega⟩, rfl, rfl⟩
        · rintro ⟨c', -, r', ⟨hr1, hr2⟩, rfl, rfl⟩
          exact ⟨(YoungDiagram.mem_iff_lt_colLen).2 hr1, by omega⟩
      rw [hu, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_range]
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hx1
        obtain ⟨_, -, h⟩ := Finset.mem_image.1 hx2
        exact hne (Prod.mk.inj h).2.symm
    have hcells2 : #((YoungDiagram.ofPartition p₁).cells.filter fun x : ℕ × ℕ => x.1 ≤ k) =
        ∑ r ∈ range (k + 1), (YoungDiagram.ofPartition p₁).rowLen r := by
      have hu : ((YoungDiagram.ofPartition p₁).cells.filter fun x : ℕ × ℕ => x.1 ≤ k) =
          (range (k + 1)).biUnion fun r =>
            (range ((YoungDiagram.ofPartition p₁).rowLen r)).image fun c => (r, c) := by
        ext ⟨r, c⟩
        simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨hc, hr⟩ => ⟨r, by omega, c, hc, rfl, rfl⟩,
          fun ⟨r', hr', c', hc', h1, h2⟩ => by subst h1; subst h2; exact ⟨hc', by omega⟩⟩
      rw [hu, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_range]
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hx1
        obtain ⟨_, -, h⟩ := Finset.mem_image.1 hx2
        exact hne (Prod.mk.inj h).1.symm
    exact hcells1.symm.trans hcells2
  have hle := (Finset.sum_le_sum hcol_le).trans hsum_min.le
  rw [← hcol_part] at hle
  omega

/-- Dominance vanishing via column-alternator pigeonhole: if
`∑_{r ≤ k} rowLen(p₁, r) < ∑_{r ≤ k} rowLen(p₂, r)`, then
`youngWeightMat p₁ (fillContent (hwFill p₂)) = 0`. -/
private theorem youngWeightMat_hwFill_eq_zero_of_sum_rowLen_lt {N d : ℕ}
    (p₁ p₂ : Nat.Partition N)
    (_hcol₁ : (YoungDiagram.ofPartition p₁).colLen 0 ≤ d)
    (hcol₂ : (YoungDiagram.ofPartition p₂).colLen 0 ≤ d)
    (k : ℕ)
    (hlt : ∑ r ∈ range (k + 1), (YoungDiagram.ofPartition p₁).rowLen r <
      ∑ r ∈ range (k + 1), (YoungDiagram.ofPartition p₂).rowLen r) :
    youngWeightMat (d := d) p₁ (fillContent (hwFill p₂ d hcol₂)) = 0 := by
  ext f g
  rw [Matrix.zero_apply, youngWeightMat, weightProj, Matrix.mul_diagonal]
  split_ifs with hfg
  · rw [youngIdempotent, map_smul, Matrix.smul_apply, smul_eq_mul, youngSymmetrizer_eq_ysym,
      tensorAction_ysym_apply]
    suffices h0 : ∑ q ∈ YoungTab.colStab (tabCell p₁), ∑ r ∈ YoungTab.rowStab (tabCell p₁),
        (if g = f ∘ ⇑(q * r) then ((Perm.sign q : ℤ) : ℂ) else 0) = 0 by
      rw [h0, mul_zero, zero_mul]
    by_cases hex : ∃ (q : Perm (Fin N)) (r : Perm (Fin N)),
        q ∈ YoungTab.colStab (tabCell p₁) ∧ r ∈ YoungTab.rowStab (tabCell p₁) ∧ g = f ∘ ⇑(q * r)
    · obtain ⟨q₀, r₀, -, -, hgr⟩ := hex
      -- `fillContent f = fillContent g = fillContent (hwFill p₂)`
      have hcount_f : #(univ.filter fun i : Fin N => (f i : ℕ) ≤ k) =
          ∑ r ∈ range (k + 1), (YoungDiagram.ofPartition p₂).rowLen r := by
        have hcomp : #(univ.filter fun i : Fin N => (f i : ℕ) ≤ k) =
            #(univ.filter fun i : Fin N => (g i : ℕ) ≤ k) := by
          rw [hgr]
          refine Finset.card_bij (fun i _ => (q₀ * r₀)⁻¹ i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
            have hinv : (q₀ * r₀) ((q₀ * r₀)⁻¹ i) = i := by
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
            rw [hinv]
            exact (Finset.mem_filter.1 hi).2
          · intro i₁ _ i₂ _ h; exact (q₀ * r₀)⁻¹.injective h
          · intro i hi; exact ⟨(q₀ * r₀) i, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.mem_filter.1 hi).2⟩, by simp⟩
        have hfill_eq : ∀ h : Fin N → Fin d,
            #(univ.filter fun i : Fin N => (h i : ℕ) ≤ k) =
              ∑ v ∈ univ.filter (fun v : Fin d => (v : ℕ) ≤ k), fillContent h v := by
          intro h
          have h1 : (univ.filter fun i : Fin N => (h i : ℕ) ≤ k) =
              (univ.filter (fun v : Fin d => (v : ℕ) ≤ k)).biUnion
                (fun v => univ.filter fun i => h i = v) := by
            ext i; simp
          rw [h1, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun v _ => rfl
          · intro v₁ _ v₂ _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]; intro i hi1 hi2
            exact hne ((Finset.mem_filter.1 hi1).2.symm.trans (Finset.mem_filter.1 hi2).2)
        rw [hcomp, hfill_eq g, hfg, ← hfill_eq (hwFill p₂ d hcol₂)]
        simp_rw [hwFill_val]
        have hbij : #(univ.filter fun i : Fin N => YoungTab.rowOf (tabCell p₂) i ≤ k) =
            #((YoungDiagram.ofPartition p₂).cells.filter fun x : ℕ × ℕ => x.1 ≤ k) := by
          refine Finset.card_bij (fun i _ => (tabCell p₂ i).val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.2 ⟨(tabCell p₂ i).property,
                (Finset.mem_filter.1 hi).2⟩
          · intro i₁ _ i₂ _ h; exact (tabCell p₂).injective (Subtype.ext h)
          · intro x hx
            exact ⟨(tabCell p₂).symm ⟨x, (Finset.mem_filter.1 hx).1⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [rowOf_tabCell_symm]; exact
                (Finset.mem_filter.1 hx).2⟩,
              by simp⟩
        rw [hbij]
        have h3 : ((YoungDiagram.ofPartition p₂).cells.filter fun x : ℕ × ℕ => x.1 ≤ k) =
            (range (k + 1)).biUnion fun r => (range ((YoungDiagram.ofPartition p₂).rowLen
              r)).image fun c => (r, c) := by
          ext ⟨r, c⟩
          simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
            Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨hc, hr⟩ => ⟨r, by omega, c, hc, rfl, rfl⟩,
            fun ⟨r', hr', c', hc', h1, h2⟩ => by subst h1; subst h2; exact ⟨hc', by omega⟩⟩
        rw [h3, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
        · intro r₁ _ r₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hx1
          obtain ⟨_, -, h⟩ := Finset.mem_image.1 hx2
          exact hne (Prod.mk.inj h).1.symm
      have hdup := column_collision_of_row_count_lt p₁ f k (by rw [hcount_f]; exact hlt)
      obtain ⟨i, j, hij, hcol_ij, hf_ij⟩ := hdup
      set τ : Perm (Fin N) := Equiv.swap i j
      have hτ_mem : τ ∈ YoungTab.colStab (tabCell p₁) := by
        rw [YoungTab.mem_colStab]
        intro x
        by_cases h1 : x = i
        · subst h1; simp [τ, hcol_ij]
        · by_cases h2 : x = j
          · subst h2; simp [τ, hcol_ij]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hfτ : f ∘ ⇑τ = f := by
        funext x
        simp only [Function.comp_apply, τ]
        by_cases h1 : x = i
        · subst h1; simp [hf_ij]
        · by_cases h2 : x = j
          · subst h2; simp [hf_ij]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      set S := ∑ q ∈ YoungTab.colStab (tabCell p₁), ∑ r ∈ YoungTab.rowStab (tabCell p₁),
          (if g = f ∘ ⇑(q * r) then ((Perm.sign q : ℤ) : ℂ) else 0)
      have hneg : S = -S := by
        simp only [S, ← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun q => τ * q) (fun q => τ * q)
          (fun q hq => YoungTab.mul_mem_colStab _ hτ_mem hq)
          (fun q hq => YoungTab.mul_mem_colStab _ hτ_mem hq)
          (fun q _ => by simp [τ, ← mul_assoc])
          (fun q _ => by simp [τ, ← mul_assoc])
          fun q _ => ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        have hcomp : f ∘ ⇑(τ * q * r) = f ∘ ⇑(q * r) := by
          rw [mul_assoc, Perm.coe_mul, ← Function.comp_assoc, hfτ]
        rw [hcomp, Perm.sign_mul, Perm.sign_swap hij]
        split_ifs <;> push_cast <;> ring
      have h2S : (2 : ℂ) * S = 0 := by linear_combination hneg
      exact (mul_eq_zero.1 h2S).resolve_left (by norm_num)
    · push Not at hex
      refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun r hr => ?_
      rw [ite_eq_right (hex q r hq hr)]
  · exact mul_zero _

/-- Off-diagonal Schur vanishing on `youngIdempotent` when `p₁` has strictly smaller partial
row sum than `p₂`. -/
private theorem youngIdempotent_mul_commU_mul_youngIdempotent_eq_zero_of_lt {N d : ℕ}
    (p₁ p₂ : Nat.Partition N)
    (hcol₁ : (YoungDiagram.ofPartition p₁).colLen 0 ≤ d)
    (hcol₂ : (YoungDiagram.ofPartition p₂).colLen 0 ≤ d)
    (k : ℕ)
    (hlt : ∑ r ∈ range (k + 1), (YoungDiagram.ofPartition p₁).rowLen r <
      ∑ r ∈ range (k + 1), (YoungDiagram.ofPartition p₂).rowLen r)
    (Q : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hQ : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * Q =
        Q * tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ))) :
    tensorAction (d := d) (youngIdempotent p₁) * Q *
      tensorAction (d := d) (youngIdempotent p₂) = 0 := by
  set E₁ := tensorAction (d := d) (youngIdempotent p₁)
  set E₂ := tensorAction (d := d) (youngIdempotent p₂)
  set v0 := hwVec p₂ d hcol₂
  set f0 := hwFill p₂ d hcol₂
  set T := E₁ * Q
  set e : (Fin N → Fin d) → ℂ := Pi.single f0 1
  have hcolumn : ∀ (A : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (f : Fin N → Fin d),
      (A *ᵥ e) f = A f f0 := fun A f => by simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hv0 : v0 = E₂ *ᵥ e := by funext f; rw [hcolumn]; rfl
  have hE₁X : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      E₁ * tensorMat (fun _ : Fin N => M) = tensorMat (fun _ : Fin N => M) * E₁ :=
    fun M => tensorAction_mul_tensorMat _ M
  have hE₂X : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      E₂ * tensorMat (fun _ : Fin N => M) = tensorMat (fun _ : Fin N => M) * E₂ :=
    fun M => tensorAction_mul_tensorMat _ M
  have hcommU : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * T =
        T * tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) := fun U => by
    rw [show T = E₁ * Q from rfl, ← Matrix.mul_assoc, ← hE₁X, Matrix.mul_assoc, hQ U,
      ← Matrix.mul_assoc]
  have hcommQ := tensorMat_mul_comm_of_unitary Q hQ
  have hPiQ := mul_weightProj_comm_of_tensorMat Q hcommQ (fillContent f0)
  have hPiv : weightProj (fillContent f0) *ᵥ v0 = v0 := by
    rw [show v0 = hwVec p₂ d hcol₂ from rfl, ← youngWeightMat_mulVec_single_hwFill p₂ d hcol₂,
      youngWeightMat, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← tensorAction_mul_weightProj_comm,
      Matrix.mul_assoc, weightProj_mul_self]
  have hTv : T *ᵥ v0 = 0 := by
    have h0 := youngWeightMat_hwFill_eq_zero_of_sum_rowLen_lt p₁ p₂ hcol₁ hcol₂ k hlt
    calc T *ᵥ v0 = (E₁ * Q * weightProj (fillContent f0)) *ᵥ v0 := by
          conv_rhs => rw [← Matrix.mulVec_mulVec, hPiv]
      _ = (E₁ * weightProj (fillContent f0) * Q) *ᵥ v0 := by
          rw [Matrix.mul_assoc, hPiQ, ← Matrix.mul_assoc]
      _ = youngWeightMat (d := d) p₁ (fillContent (hwFill p₂ d hcol₂)) *ᵥ (Q *ᵥ v0) := by
          rw [youngWeightMat, Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.zero_mulVec]
  have hN : ∀ f (M : Matrix (Fin d) (Fin d) ℂ),
      ∑ h, (T * E₂) f h * tensorMat (fun _ : Fin N => M) h f0 = 0 := by
    intro f M
    have hC : ∀ B : Matrix (Fin d) (Fin d) ℂ,
        ∑ a, ∑ b, Matrix.of (fun a b => if b = f0 then (T * E₂) f a else 0) a b *
          tensorMat (fun _ : Fin N => B) a b =
        ∑ h, (T * E₂) f h * tensorMat (fun _ : Fin N => B) h f0 := by
      intro B
      simp only [Matrix.of_apply, ite_mul, zero_mul]
      exact sum_sum_ite_eq_right (fun a b => (T * E₂) f a * tensorMat (fun _ : Fin N => B) a b) f0
    rw [← hC]
    refine tensorPoly_eq_zero_of_unitary _ (fun U hU => ?_) M
    rw [hC]
    set X := tensorMat (fun _ : Fin N => U)
    have h1 : ∑ h, (T * E₂) f h * X h f0 = ((T * E₂ * X) *ᵥ e) f := by
      rw [hcolumn, Matrix.mul_apply]
    have h2 : (T * E₂ * X) *ᵥ e = 0 := by
      have hX : T * X = X * T := (hcommU ⟨U, hU⟩).symm
      have hEX' : E₂ * X = X * E₂ := hE₂X U
      calc (T * E₂ * X) *ᵥ e
          = (T * (E₂ * X)) *ᵥ e := by rw [Matrix.mul_assoc]
        _ = (T * (X * E₂)) *ᵥ e := by rw [hEX']
        _ = ((T * X) * E₂) *ᵥ e := by rw [← Matrix.mul_assoc]
        _ = (X * T) *ᵥ (E₂ *ᵥ e) := by rw [hX, ← Matrix.mulVec_mulVec]
        _ = X *ᵥ (T *ᵥ v0) := by rw [← hv0, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hTv, Matrix.mulVec_zero]
    rw [h1, h2, Pi.zero_apply]
  have hNA := mul_tensorAction_rowSym_eq_zero p₂ hcol₂ (T * E₂) hN
  rw [Matrix.mul_assoc, tensorAction_youngIdempotent_mul_rowSym, Matrix.mul_smul] at hNA
  have hcard : (#(YoungTab.rowStab (tabCell p₂)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (YoungTab.one_mem_rowStab _))
  exact (smul_eq_zero.1 hNA).resolve_left hcard

/-- Conjugation average of `youngIdempotent p` over `S_N` equals `(f^p)⁻¹ • centralIdempotent p`. -/
theorem avg_conj_youngIdempotent {N : ℕ} (p : Nat.Partition N) :
    (N.factorial : ℂ)⁻¹ • ∑ σ : Perm (Fin N),
        MonoidAlgebra.single σ (1 : ℂ) * youngIdempotent p * MonoidAlgebra.single σ⁻¹ (1 : ℂ) =
      (spechtChar p 1)⁻¹ • centralIdempotent p := by
  have havg := avgBlockLeft_youngIdempotent (le_rfl : N ≤ N) p
  have hbp_id : ∀ τ : Perm (Fin N), blockPerm (le_rfl : N ≤ N) τ 1 = τ := fun τ => by
    ext i
    have hi : i = blockEquiv (le_rfl : N ≤ N) (Sum.inl i) := by ext; simp [blockEquiv]
    conv_lhs => rw [hi, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp [blockEquiv]
  have hblk_id : ∀ x : MonoidAlgebra ℂ (Perm (Fin N)), blockLeftAlg (le_rfl : N ≤ N) x = x := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [map_add, h₁, h₂]
    | single σ r => rw [blockLeftAlg_single, hbp_id]
  have havg_eq : ∀ X : MonoidAlgebra ℂ (Perm (Fin N)),
      avgBlockLeft (le_rfl : N ≤ N) X =
        (N.factorial : ℂ)⁻¹ • ∑ σ : Perm (Fin N),
          MonoidAlgebra.single σ (1 : ℂ) * X * MonoidAlgebra.single σ⁻¹ (1 : ℂ) := by
    intro X
    unfold avgBlockLeft
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by rw [hbp_id σ, hbp_id σ⁻¹]
  rw [hblk_id, hblk_id, havg_eq] at havg
  unfold youngIdempotent
  rw [youngKappa_eq, inv_div] at havg
  exact havg

/-- **Off-diagonal Schur vanishing on `centralProj`**: for any `Q` commuting with `U^{⊗ N}` and
distinct `p₁ ≠ p₂ : Nat.Partition N` with `colLen 0 ≤ d`, `centralProj p₁ * Q * centralProj p₂
= 0`. -/
theorem centralProj_mul_commU_mul_centralProj_eq_zero {N d : ℕ}
    (p₁ p₂ : Nat.Partition N) (hne : p₁ ≠ p₂)
    (hcol₁ : (YoungDiagram.ofPartition p₁).colLen 0 ≤ d)
    (hcol₂ : (YoungDiagram.ofPartition p₂).colLen 0 ≤ d)
    (Q : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hQ : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * Q =
        Q * tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ))) :
    centralProj (d := d) p₁ * Q * centralProj (d := d) p₂ = 0 := by
  have hof_lt : ∀ (a b : Nat.Partition N)
      (hca : (YoungDiagram.ofPartition a).colLen 0 ≤ d)
      (hcb : (YoungDiagram.ofPartition b).colLen 0 ≤ d)
      (k : ℕ)
      (hlt : ∑ r ∈ range (k + 1), (YoungDiagram.ofPartition a).rowLen r <
        ∑ r ∈ range (k + 1), (YoungDiagram.ofPartition b).rowLen r)
      (M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
      (hM : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * M =
          M * tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ))),
      centralProj (d := d) a * M * centralProj (d := d) b = 0 := by
    intro a b hca hcb k hlt M hM
    have hca_eq : centralProj (d := d) a = (spechtChar a 1 / (N.factorial : ℂ)) •
        ∑ σ : Perm (Fin N), permTensorMat (d := d) σ *
          tensorAction (d := d) (youngIdempotent a) * permTensorMat (d := d) σ⁻¹ := by
      have h1 := congrArg (tensorAction (d := d)) (avg_conj_youngIdempotent a)
      simp only [map_smul, map_sum, map_mul, tensorAction_single, one_smul] at h1
      have hfa := spechtChar_one_ne_zero' a
      rw [centralProj, ← one_smul ℂ (tensorAction (centralIdempotent a)), ← mul_inv_cancel₀ hfa,
        mul_smul, ← h1, smul_smul, div_eq_mul_inv]
    have hcb_eq : centralProj (d := d) b = (spechtChar b 1 / (N.factorial : ℂ)) •
        ∑ τ : Perm (Fin N), permTensorMat (d := d) τ *
          tensorAction (d := d) (youngIdempotent b) * permTensorMat (d := d) τ⁻¹ := by
      have h1 := congrArg (tensorAction (d := d)) (avg_conj_youngIdempotent b)
      simp only [map_smul, map_sum, map_mul, tensorAction_single, one_smul] at h1
      have hfb := spechtChar_one_ne_zero' b
      rw [centralProj, ← one_smul ℂ (tensorAction (centralIdempotent b)), ← mul_inv_cancel₀ hfb,
        mul_smul, ← h1, smul_smul, div_eq_mul_inv]
    rw [hca_eq, hcb_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_mul,
      Matrix.sum_mul]
    have hzero : ∀ σ τ : Perm (Fin N),
        permTensorMat (d := d) σ * tensorAction (d := d) (youngIdempotent a) *
          permTensorMat (d := d) σ⁻¹ * M *
          (permTensorMat (d := d) τ * tensorAction (d := d) (youngIdempotent b) *
            permTensorMat (d := d) τ⁻¹) = 0 := by
      intro σ τ
      set M' := permTensorMat (d := d) σ⁻¹ * M * permTensorMat (d := d) τ
      have hM' : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * M' =
            M' * tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) := by
        intro U
        have hP : ∀ π : Perm (Fin N),
            tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * permTensorMat (d := d) π =
              permTensorMat (d := d) π * tensorMat (fun _ : Fin N => (U : Matrix (Fin d)
                (Fin d) ℂ)) := fun π => by
          have := (tensorAction_mul_tensorMat (MonoidAlgebra.single π (1 : ℂ)) (U : Matrix
            (Fin d) (Fin d) ℂ)).symm
          simpa [tensorAction_single] using this
        simp only [M']
        calc tensorMat (fun _ => (U : Matrix (Fin d) (Fin d) ℂ)) * (permTensorMat σ⁻¹ * M *
          permTensorMat τ)
            = (tensorMat (fun _ => (U : Matrix (Fin d) (Fin d) ℂ)) * permTensorMat σ⁻¹) * M *
              permTensorMat τ := by
              simp only [Matrix.mul_assoc]
          _ = permTensorMat σ⁻¹ * (tensorMat (fun _ => (U : Matrix (Fin d) (Fin d) ℂ)) * M) *
            permTensorMat τ := by
              rw [hP σ⁻¹]; simp only [Matrix.mul_assoc]
          _ = permTensorMat σ⁻¹ * M * (tensorMat (fun _ => (U : Matrix (Fin d) (Fin d) ℂ)) *
            permTensorMat τ) := by
              rw [hM U]; simp only [Matrix.mul_assoc]
          _ = permTensorMat σ⁻¹ * M * permTensorMat τ * tensorMat (fun _ => (U : Matrix (Fin d)
            (Fin d) ℂ)) := by
              rw [hP τ]; simp only [Matrix.mul_assoc]
      have h0 := youngIdempotent_mul_commU_mul_youngIdempotent_eq_zero_of_lt a b hca hcb k hlt M'
        hM'
      calc permTensorMat σ * tensorAction (youngIdempotent a) * permTensorMat σ⁻¹ * M *
              (permTensorMat τ * tensorAction (youngIdempotent b) * permTensorMat τ⁻¹)
          = permTensorMat σ * (tensorAction (youngIdempotent a) * M' *
            tensorAction (youngIdempotent b)) *
              permTensorMat τ⁻¹ := by simp only [M', Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    simp_rw [Matrix.mul_sum, hzero]
    simp
  -- Pick the first row `k` where `rowLen p₁ k ≠ rowLen p₂ k`
  have hex : ∃ k : ℕ, (YoungDiagram.ofPartition p₁).rowLen k ≠
    (YoungDiagram.ofPartition p₂).rowLen k := by
    by_contra hall; push Not at hall
    apply hne
    exact ofPartition_injective (le_antisymm
      ((le_iff_rowLen_le _ _).2 fun r => (hall r).le)
      ((le_iff_rowLen_le _ _).2 fun r => (hall r).ge))
  classical
  let k := Nat.find hex
  have hk_ne : (YoungDiagram.ofPartition p₁).rowLen k ≠ (YoungDiagram.ofPartition p₂).rowLen k :=
    Nat.find_spec hex
  have hk_eq : ∀ r < k, (YoungDiagram.ofPartition p₁).rowLen r =
    (YoungDiagram.ofPartition p₂).rowLen r :=
    fun r hr => of_not_not (Nat.find_min hex hr)
  have hsum_eq : ∑ r ∈ range k, (YoungDiagram.ofPartition p₁).rowLen r =
      ∑ r ∈ range k, (YoungDiagram.ofPartition p₂).rowLen r :=
    Finset.sum_congr rfl fun r hr => hk_eq r (Finset.mem_range.1 hr)
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · refine hof_lt p₁ p₂ hcol₁ hcol₂ k ?_ Q hQ
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq]; omega
  · have hQh : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * Qᴴ =
          Qᴴ * tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) := by
      intro U
      have hU := congrArg Matrix.conjTranspose (hQ U⁻¹)
      have hinv : ((U⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)ᴴ =
          (U : Matrix (Fin d) (Fin d) ℂ) := by
        change (star (U : Matrix (Fin d) (Fin d) ℂ))ᴴ = _
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.conjTranspose_mul, ← tensorMat_conjTranspose, hinv] at hU
      exact hU.symm
    have h0 := hof_lt p₂ p₁ hcol₂ hcol₁ k (by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq]; omega) Qᴴ hQh
    have h0' := congrArg Matrix.conjTranspose h0
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at h0'
    rw [centralProj_isHermitian p₁, centralProj_isHermitian p₂, ← Matrix.mul_assoc] at h0'
    exact h0'

/-- **3-line Schur–Weyl on each isotypic block**: if `Q` commutes with `U^{⊗ N}` for all `U ∈ U(d)`,
then `centralProj p * Q * centralProj p = tensorAction z` for some `z ∈ ℂ[S_N]`. -/
private theorem exists_tensorAction_eq_centralProj_mul_commU_mul_centralProj {N d : ℕ}
    (p : Nat.Partition N) (hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ d)
    (Q : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
    (hQ : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * Q =
        Q * tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ))) :
    ∃ z : MonoidAlgebra ℂ (Perm (Fin N)),
      centralProj (d := d) p * Q * centralProj (d := d) p = tensorAction (d := d) z := by
  have hcp_eq : centralProj (d := d) p = (spechtChar p 1 / (N.factorial : ℂ)) •
      ∑ σ : Perm (Fin N), permTensorMat (d := d) σ *
        tensorAction (d := d) (youngIdempotent p) * permTensorMat (d := d) σ⁻¹ := by
    have h1 := congrArg (tensorAction (d := d)) (avg_conj_youngIdempotent p)
    simp only [map_smul, map_sum, map_mul, tensorAction_single, one_smul] at h1
    have hfp := spechtChar_one_ne_zero' p
    rw [centralProj, ← one_smul ℂ (tensorAction (centralIdempotent p)), ← mul_inv_cancel₀ hfp,
      mul_smul, ← h1, smul_smul, div_eq_mul_inv]
  have hsc : ∀ σ τ : Perm (Fin N), ∃ c : ℂ,
      tensorAction (d := d) (youngIdempotent p) *
        (permTensorMat (d := d) σ⁻¹ * Q * permTensorMat (d := d) τ) *
        tensorAction (d := d) (youngIdempotent p) =
      c • tensorAction (d := d) (youngIdempotent p) := by
    intro σ τ
    refine youngIdempotent_mul_commU_mul_youngIdempotent_eq_smul p hcol _ fun U => ?_
    have hP : ∀ π : Perm (Fin N),
        tensorMat (fun _ : Fin N => (U : Matrix (Fin d) (Fin d) ℂ)) * permTensorMat (d := d) π =
          permTensorMat (d := d) π * tensorMat (fun _ : Fin N => (U : Matrix (Fin d)
            (Fin d) ℂ)) := fun π => by
      have := (tensorAction_mul_tensorMat (MonoidAlgebra.single π (1 : ℂ)) (U : Matrix (Fin d)
        (Fin d) ℂ)).symm
      simpa [tensorAction_single] using this
    calc tensorMat (fun _ => (U : Matrix (Fin d) (Fin d) ℂ)) * (permTensorMat σ⁻¹ * Q *
      permTensorMat τ)
        = (tensorMat (fun _ => (U : Matrix (Fin d) (Fin d) ℂ)) * permTensorMat σ⁻¹) * Q *
          permTensorMat τ := by
          simp only [Matrix.mul_assoc]
      _ = permTensorMat σ⁻¹ * (tensorMat (fun _ => (U : Matrix (Fin d) (Fin d) ℂ)) * Q) *
        permTensorMat τ := by
          rw [hP σ⁻¹]; simp only [Matrix.mul_assoc]
      _ = permTensorMat σ⁻¹ * Q * (tensorMat (fun _ => (U : Matrix (Fin d) (Fin d) ℂ)) *
        permTensorMat τ) := by
          rw [hQ U]; simp only [Matrix.mul_assoc]
      _ = permTensorMat σ⁻¹ * Q * permTensorMat τ * tensorMat (fun _ => (U : Matrix (Fin d)
        (Fin d) ℂ)) := by
          rw [hP τ]; simp only [Matrix.mul_assoc]
  choose c hc using hsc
  refine ⟨((spechtChar p 1 / (N.factorial : ℂ)) ^ 2) • ∑ σ : Perm (Fin N), ∑ τ : Perm (Fin N),
      c σ τ • (MonoidAlgebra.single σ (1 : ℂ) * youngIdempotent p *
        MonoidAlgebra.single τ⁻¹ (1 : ℂ)), ?_⟩
  rw [hcp_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq,
    Matrix.sum_mul, Matrix.sum_mul]
  simp only [map_smul, map_sum, map_mul, tensorAction_single, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  calc permTensorMat σ * tensorAction (youngIdempotent p) * permTensorMat σ⁻¹ * Q *
          (permTensorMat τ * tensorAction (youngIdempotent p) * permTensorMat τ⁻¹)
      = permTensorMat σ * (tensorAction (youngIdempotent p) *
          (permTensorMat σ⁻¹ * Q * permTensorMat τ) * tensorAction (youngIdempotent p)) *
          permTensorMat τ⁻¹ := by simp only [Matrix.mul_assoc]
    _ = c σ τ • (permTensorMat σ * tensorAction (youngIdempotent p) * permTensorMat τ⁻¹) := by
        rw [hc σ τ, Matrix.mul_smul, Matrix.smul_mul]

/-- Unitary equivariance of the Levi-Civita block matrix:
`tensorMat (fun _ => U) * PsiM = (U.det ^ s) • (PsiM * tensorMat (fun _ => U.map (starRingEnd
ℂ)))`. -/
theorem tensorMat_mul_PsiM_of_unitary {s n : ℕ}
    (U : Matrix.unitaryGroup (Fin (n + 2)) ℂ) :
    let Um : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := U
    tensorMat (fun _ : Fin (s * (n + 1)) => Um) * PsiM (s := s) (n := n) =
      (Um.det ^ s) • (PsiM (s := s) (n := n) * tensorMat (fun _ : Fin s => Um.map
        (starRingEnd ℂ))) := by
  intro Um
  have hU_mul : Umᴴ * Um = 1 := by
    have := U.property.1; rwa [Matrix.star_eq_conjTranspose] at this
  have hblk : ∀ (G : Fin (n + 1) → Fin (n + 2)) (a : Fin (n + 2)),
      ∑ G' : Fin (n + 1) → Fin (n + 2), (∏ y : Fin (n + 1), Um (G y) (G' y)) * epsLC a G' =
        Um.det * ∑ b : Fin (n + 2), starRingEnd ℂ (Um b a) * epsLC b G := by
    intro G a
    have hdet : ∀ b : Fin (n + 2),
        ∑ a' : Fin (n + 2), Um b a' *
          ∑ G' : Fin (n + 1) → Fin (n + 2), (∏ y : Fin (n + 1), Um (G y) (G' y)) * epsLC a' G' =
        Um.det * epsLC b G := by
      intro b
      let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
        Matrix.of fun i j => Um ((Fin.cons b G : Fin (n + 2) → Fin (n + 2)) i) j
      have hM_det : M.det = Um.det * epsLC b G := by
        by_cases hbij : Function.Bijective (Fin.cons b G : Fin (n + 2) → Fin (n + 2))
        · let π : Perm (Fin (n + 2)) := Equiv.ofBijective _ hbij
          have hM_sub : M = Um.submatrix π id := by ext i j; rfl
          rw [hM_sub, Matrix.det_permute, epsLC, sgnC, dite_eq_left hbij, mul_comm]
        · have hnotinj : ¬ Function.Injective (Fin.cons b G : Fin (n + 2) → Fin (n + 2)) :=
            fun hi => hbij (Finite.injective_iff_bijective.1 hi)
          obtain ⟨i, j, hij, hne⟩ : ∃ i j,
              (Fin.cons b G : Fin (n + 2) → Fin (n + 2)) i =
              (Fin.cons b G : Fin (n + 2) → Fin (n + 2)) j ∧ i ≠ j := by
            by_contra h; push Not at h; exact hnotinj fun i j hij => h i j hij
          have hrow : M i = M j := by funext k; simp [M, hij]
          rw [Matrix.det_zero_of_row_eq hne hrow, epsLC, sgnC, dite_eq_right hbij, mul_zero]
      rw [← hM_det, ← Matrix.det_transpose, Matrix.det_apply']
      have hsum_f : ∑ a' : Fin (n + 2), Um b a' *
            ∑ G' : Fin (n + 1) → Fin (n + 2), (∏ y : Fin (n + 1), Um (G y) (G' y)) * epsLC a' G' =
          ∑ f : Fin (n + 2) → Fin (n + 2), (∏ i : Fin (n + 2), M i (f i)) * sgnC f := by
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        let eC : (Fin (n + 2) × (Fin (n + 1) → Fin (n + 2))) ≃ (Fin (n + 2) → Fin (n + 2)) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun f => (f 0, fun y => f y.succ)
            left_inv := fun ⟨a', G'⟩ => by ext <;> simp
            right_inv := fun f => by funext i; refine Fin.cases (by simp) (fun y => by simp) i }
        refine Fintype.sum_equiv eC _ _ fun ⟨a', G'⟩ => ?_
        simp only [eC, Equiv.coe_fn_mk, M, Matrix.of_apply, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ, epsLC]
        ring
      rw [hsum_f]
      have hsub : ∑ f : Fin (n + 2) → Fin (n + 2), (∏ i : Fin (n + 2), M i (f i)) * sgnC f =
          ∑ f ∈ univ.filter (fun f : Fin (n + 2) → Fin (n + 2) => Function.Bijective f),
            (∏ i : Fin (n + 2), M i (f i)) * sgnC f := by
        refine (Finset.sum_subset (Finset.filter_subset _ univ) fun f _ hnot => ?_).symm
        have hnb : ¬ Function.Bijective f := fun hb => hnot
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
        rw [sgnC, dite_eq_right hnb, mul_zero]
      rw [hsub]
      symm
      refine Finset.sum_bij (fun (π : Perm (Fin (n + 2))) _ => (π : Fin (n + 2) → Fin (n + 2)))
        (fun π _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, π.bijective⟩)
        (fun _ _ _ _ h => Equiv.ext (congrFun h)) ?_ ?_
      · intro f hf
        exact ⟨Equiv.ofBijective f (Finset.mem_filter.1 hf).2, Finset.mem_univ _, rfl⟩
      · intro π _
        have hbij : Function.Bijective (π : Fin (n + 2) → Fin (n + 2)) := π.bijective
        rw [sgnC, dite_eq_left hbij, mul_comm]
        have hπeq : Equiv.ofBijective (⇑π) hbij = π := Equiv.ext fun _ => rfl
        rw [hπeq]
        rfl
    calc ∑ G' : Fin (n + 1) → Fin (n + 2), (∏ y : Fin (n + 1), Um (G y) (G' y)) * epsLC a G'
        = ∑ a' : Fin (n + 2), (if a = a' then (1 : ℂ) else 0) *
            ∑ G' : Fin (n + 1) → Fin (n + 2), (∏ y : Fin (n + 1), Um (G y) (G' y)) *
              epsLC a' G' := by
          simp
      _ = ∑ a' : Fin (n + 2), (∑ b : Fin (n + 2), starRingEnd ℂ (Um b a) * Um b a') *
            ∑ G' : Fin (n + 1) → Fin (n + 2), (∏ y : Fin (n + 1), Um (G y) (G' y)) *
              epsLC a' G' := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          have h1 := congrFun (congrFun hU_mul a) a'
          rw [Matrix.mul_apply, Matrix.one_apply] at h1
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at h1
          rw [h1]
      _ = ∑ b : Fin (n + 2), starRingEnd ℂ (Um b a) *
            ∑ a' : Fin (n + 2), Um b a' *
              ∑ G' : Fin (n + 1) → Fin (n + 2), (∏ y : Fin (n + 1), Um (G y) (G' y)) *
                epsLC a' G' := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ =>
            Finset.sum_congr rfl fun G' _ => by ring
      _ = ∑ b : Fin (n + 2), starRingEnd ℂ (Um b a) * (Um.det * epsLC b G) := by
          simp_rw [hdet]
      _ = Um.det * ∑ b : Fin (n + 2), starRingEnd ℂ (Um b a) * epsLC b G := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
  ext F a
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  have hL : ∑ F' : Fin (s * (n + 1)) → Fin (n + 2),
        tensorMat (fun _ : Fin (s * (n + 1)) => Um) F F' * PsiM (s := s) (n := n) F' a =
      ∏ l : Fin s, ∑ G' : Fin (n + 1) → Fin (n + 2),
        (∏ y : Fin (n + 1), Um (F (eB (l, y))) (G' y)) * epsLC (a l) G' := by
    have h1 : ∀ F' : Fin (s * (n + 1)) → Fin (n + 2),
        tensorMat (fun _ : Fin (s * (n + 1)) => Um) F F' * PsiM (s := s) (n := n) F' a =
        ∏ l : Fin s, ((∏ y : Fin (n + 1), Um (F (eB (l, y))) (F' (eB (l, y)))) *
          epsLC (a l) (fun y => F' (eB (l, y)))) := by
      intro F'
      simp only [tensorMat, PsiM]
      have hprod : ∏ x : Fin (s * (n + 1)), Um (F x) (F' x) =
          ∏ l : Fin s, ∏ y : Fin (n + 1), Um (F (eB (l, y))) (F' (eB (l, y))) := by
        rw [← Fintype.prod_prod_type']
        exact (Fintype.prod_equiv eB _ _ (fun _ => rfl)).symm
      rw [hprod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    have h2 := sum_comp_eB (s := s) (n := n) (X := Fin (n + 2))
      (fun F' => ∏ l : Fin s, ((∏ y : Fin (n + 1), Um (F (eB (l, y))) (F' (l, y))) *
        epsLC (a l) (fun y => F' (l, y))))
    simp only [Function.comp_apply] at h2
    rw [h2, sum_blocks (fun l G' => (∏ y : Fin (n + 1), Um (F (eB (l, y))) (G' y)) *
      epsLC (a l) G')]
  rw [hL]
  simp_rw [hblk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [PsiM, tensorMat, Matrix.map_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => by ring

/-- `antiS` commutes with `blkAlg u` for every `u ∈ ℂ[S_s]`. -/
private theorem blkAlg_mul_antiS_comm {s n : ℕ} (u : MonoidAlgebra ℂ (Perm (Fin s))) :
    blkAlg (n := n) u * antiS (s := s) (n := n) = antiS (s := s) (n := n) * blkAlg (n := n) u := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
    rw [map_add, add_mul (blkAlg (n := n) u₁) (blkAlg (n := n) u₂) (antiS (s := s) (n := n)),
      mul_add (antiS (s := s) (n := n)) (blkAlg (n := n) u₁) (blkAlg (n := n) u₂), h₁, h₂]
  | single σ r =>
    have hblk : blkAlg (n := n) (MonoidAlgebra.single σ r) = r •
      MonoidAlgebra.single (blkPerm (n := n) σ) (1 : ℂ) := by
      have hs : MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : ℂ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul]; simp [blkAlg, blkHom]
    rw [hblk, smul_mul_assoc, mul_smul_comm]
    congr 1
    simp only [antiS, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      MonoidAlgebra.single_mul_single, mul_one]
    let eP : (Fin s → Perm (Fin (n + 1))) ≃ (Fin s → Perm (Fin (n + 1))) :=
      Equiv.arrowCongr σ (Equiv.refl _)
    refine Fintype.sum_equiv eP _ _ fun Pm => ?_
    have hprod : ∏ l : Fin s, ((Perm.sign (Pm l) : ℤ) : ℂ) =
        ∏ l : Fin s, ((Perm.sign (eP Pm l) : ℤ) : ℂ) := by
      refine (Fintype.prod_equiv σ⁻¹ _ _ fun l => ?_).symm
      change ((Perm.sign (Pm (σ⁻¹ l)) : ℤ) : ℂ) = ((Perm.sign (Pm (σ.symm l)) : ℤ) : ℂ)
      rfl
    have hperm : blkPerm (n := n) σ * blkShearN Pm = blkShearN (eP Pm) * blkPerm (n := n) σ := by
      apply Equiv.ext; intro x
      obtain ⟨⟨l, y⟩, rfl⟩ := eB.surjective x
      change blkPerm (n := n) σ (blkShearN Pm (eB (l, y))) = blkShearN (eP Pm) (blkPerm (n :=
        n) σ (eB (l, y)))
      rw [blkShearN_eB, blkPerm_eB, blkPerm_eB, blkShearN_eB]
      simp [eP, Equiv.arrowCongr_apply]
    rw [hprod, hperm]

/-- `antiS * antiS = (n + 1)!^s • antiS`. -/
private theorem antiS_mul_antiS {s n : ℕ} :
    antiS (s := s) (n := n) * antiS (s := s) (n := n) =
      (((n + 1).factorial : ℂ) ^ s) • antiS (s := s) (n := n) := by
  have hshift : ∀ Pm₂ : Fin s → Perm (Fin (n + 1)),
      ∑ Pm₁ : Fin s → Perm (Fin (n + 1)),
        ((∏ l, ((Perm.sign (Pm₁ l) : ℤ) : ℂ)) * ∏ l, ((Perm.sign (Pm₂ l) : ℤ) : ℂ)) •
          MonoidAlgebra.single (blkShearN Pm₁ * blkShearN Pm₂) (1 : ℂ) =
      antiS (s := s) (n := n) := by
    intro Pm₂
    let eR : (Fin s → Perm (Fin (n + 1))) ≃ (Fin s → Perm (Fin (n + 1))) :=
      Equiv.piCongrRight fun l => Equiv.mulRight (Pm₂ l)
    unfold antiS
    refine Fintype.sum_equiv eR _ _ fun Pm₁ => ?_
    have hmul : blkShearN Pm₁ * blkShearN Pm₂ = blkShearN (eR Pm₁) := by
      ext x
      obtain ⟨⟨l, y⟩, rfl⟩ := eB.surjective x
      simp [Perm.mul_apply, blkShearN_eB, eR]
    have hsign : (∏ l, ((Perm.sign (Pm₁ l) : ℤ) : ℂ)) * ∏ l, ((Perm.sign (Pm₂ l) : ℤ) : ℂ) =
        ∏ l, ((Perm.sign (eR Pm₁ l) : ℤ) : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      simp [eR, Perm.sign_mul, Units.val_mul, Int.cast_mul]
    rw [hmul, hsign]
  calc antiS (s := s) (n := n) * antiS (s := s) (n := n)
      = ∑ Pm₁ : Fin s → Perm (Fin (n + 1)), ∑ Pm₂ : Fin s → Perm (Fin (n + 1)),
          ((∏ l, ((Perm.sign (Pm₁ l) : ℤ) : ℂ)) * ∏ l, ((Perm.sign (Pm₂ l) : ℤ) : ℂ)) •
            MonoidAlgebra.single (blkShearN Pm₁ * blkShearN Pm₂) (1 : ℂ) := by
        unfold antiS
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun Pm₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Pm₂ _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, MonoidAlgebra.single_mul_single, mul_one]
    _ = ∑ Pm₂ : Fin s → Perm (Fin (n + 1)), ∑ Pm₁ : Fin s → Perm (Fin (n + 1)),
          ((∏ l, ((Perm.sign (Pm₁ l) : ℤ) : ℂ)) * ∏ l, ((Perm.sign (Pm₂ l) : ℤ) : ℂ)) •
            MonoidAlgebra.single (blkShearN Pm₁ * blkShearN Pm₂) (1 : ℂ) := Finset.sum_comm
    _ = ∑ _Pm₂ : Fin s → Perm (Fin (n + 1)), antiS (s := s) (n := n) :=
        Finset.sum_congr rfl fun Pm₂ _ => hshift Pm₂
    _ = (((n + 1).factorial : ℂ) ^ s) • antiS (s := s) (n := n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
          Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow]

/-- `starAlg antiS = antiS`. -/
private theorem starAlg_antiS {s n : ℕ} :
    starAlg (antiS (s := s) (n := n)) = antiS (s := s) (n := n) := by
  unfold antiS
  rw [starAlg_sum]
  let eInv : (Fin s → Perm (Fin (n + 1))) ≃ (Fin s → Perm (Fin (n + 1))) :=
    Equiv.piCongrRight fun _ => Equiv.inv _
  refine Fintype.sum_equiv eInv _ _ fun Pm => ?_
  rw [starAlg_smul, starAlg_single, star_one, star_prod]
  have hsg : ∏ l : Fin s, star ((Perm.sign (Pm l) : ℤ) : ℂ) =
      ∏ l : Fin s, ((Perm.sign (eInv Pm l) : ℤ) : ℂ) :=
    Finset.prod_congr rfl fun l _ => by simp [eInv]
  have hinv : (blkShearN Pm)⁻¹ = blkShearN (eInv Pm) := by
    apply Equiv.ext; intro x
    obtain ⟨⟨l, y⟩, rfl⟩ := eB.surjective x
    have h1 : blkShearN Pm (blkShearN (eInv Pm) (eB (l, y))) = eB (l, y) := by
      simp [blkShearN_eB, eInv]
    have h2 := congrArg (⇑((blkShearN Pm)⁻¹)) h1
    simpa using h2.symm
  rw [hsg, hinv]

/-- Trace of `spechtAct μ (blkAlg u * antiS)` at `μ = compDiag γ s (n + 2)` when
`centralIdempotent γ * u = u`. -/
private theorem trace_spechtAct_blkAlg_mul_antiS {s n : ℕ} (γ : Nat.Partition s)
    (hγcol : (YoungDiagram.ofPartition γ).colLen 0 ≤ n + 2)
    (u : MonoidAlgebra ℂ (Perm (Fin s))) (hu : centralIdempotent γ * u = u)
    (μ : Nat.Partition (s * (n + 1))) (hμ : YoungDiagram.ofPartition μ =
      compDiag (YoungDiagram.ofPartition γ) s (n + 2)) :
    LinearMap.trace ℂ (spechtSpace μ) (spechtAct μ (blkAlg (n := n) u * antiS (s := s) (n := n))) =
      (((n + 1).factorial : ℂ) ^ s) * LinearMap.trace ℂ (spechtSpace γ) (spechtAct γ u) := by
  set y := blkAlg (n := n) u * antiS (s := s) (n := n)
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  have hy : tensorAction (d := n + 2) y = PsiM * tensorAction (d := n + 2) u * PsiMᴴ := by
    rw [map_mul, ← PsiM_mul_conjTranspose, ← Matrix.mul_assoc, tensorAction_blkAlg_mul_PsiM]
  have hchar : ∀ x : Fin (n + 2) → ℂ,
      ∑ ν : Nat.Partition (s * (n + 1)), schurPoly (YoungDiagram.ofPartition ν) x *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
      c * LinearMap.trace ℂ (spechtSpace γ) (spechtAct γ u) *
        schurPoly (YoungDiagram.ofPartition γ) (xcomp x) := by
    intro x
    rw [← trace_diag_mul_tensorAction, hy]
    have e1 : tensorMat (fun _ : Fin (s * (n + 1)) => Matrix.diagonal x) *
        (PsiM (s := s) (n := n) * tensorAction (d := n + 2) u * PsiMᴴ) =
        (tensorMat (fun _ : Fin (s * (n + 1)) => Matrix.diagonal x) * PsiM (s := s) (n := n) *
          tensorAction (d := n + 2) u) * PsiMᴴ := by
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      PsiM_conjTranspose_mul_diag_mul, Matrix.smul_mul, Matrix.trace_smul,
      trace_diag_mul_tensorAction]
    rw [Finset.sum_eq_single γ]
    · simp only [smul_eq_mul]; ring
    · intro β _ hne
      have h0 : LinearMap.trace ℂ (spechtSpace β) (spechtAct β u) = 0 := by
        rw [← hu, spechtAct_mul, spechtAct_centralIdempotent,
          ite_eq_right (Ne.symm hne), zero_smul, LinearMap.zero_comp, map_zero]
      rw [h0, mul_zero]
    · simp
  have hμcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ n + 2 := by
    rw [hμ]; exact compDiag_colLen_le _ s (n + 2)
  have hγc : (YoungDiagram.ofPartition γ).card = s := YoungDiagram.card_ofPartition γ
  have hreal : ∀ x : Fin (n + 2) → ℝ,
      ∑ ν : Nat.Partition (s * (n + 1)), ((schurPoly (YoungDiagram.ofPartition ν) x : ℝ) : ℂ) *
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
      c * LinearMap.trace ℂ (spechtSpace γ) (spechtAct γ u) *
        ((schurPoly (YoungDiagram.ofPartition μ) x : ℝ) : ℂ) := by
    intro x
    have := hchar (fun i => (x i : ℂ))
    simp_rw [schurPoly_ofReal, xcomp_ofReal, schurPoly_ofReal] at this
    rw [this, schurPoly_xcomp _ s hγcol hγc, ← hμ]
  have hzero_ne : ∀ ν : Nat.Partition (s * (n + 1)), (YoungDiagram.ofPartition ν).colLen 0 ≤ n + 2 →
      ν ≠ μ → LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) = 0 := by
    intro ν hνcol hνne
    have hνd : YoungDiagram.ofPartition ν ≠ YoungDiagram.ofPartition μ :=
      fun h => hνne (ofPartition_injective h)
    have hre := coeff_eq_zero_of_sum_schurPoly
      (fun β => (LinearMap.trace ℂ (spechtSpace β) (spechtAct β y)).re)
      (YoungDiagram.ofPartition μ) hμcol
      ((((n + 1).factorial : ℝ) ^ s) * (LinearMap.trace ℂ (spechtSpace γ) (spechtAct γ u)).re)
      (fun x => by
        have h := congrArg Complex.re (hreal x)
        rw [Complex.re_sum] at h
        simp only [c, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at h
        rw [← h]; exact Finset.sum_congr rfl fun β _ => mul_comm _ _) ν hνcol hνd
    have him := coeff_eq_zero_of_sum_schurPoly
      (fun β => (LinearMap.trace ℂ (spechtSpace β) (spechtAct β y)).im)
      (YoungDiagram.ofPartition μ) hμcol
      ((((n + 1).factorial : ℝ) ^ s) * (LinearMap.trace ℂ (spechtSpace γ) (spechtAct γ u)).im)
      (fun x => by
        have h := congrArg Complex.im (hreal x)
        rw [Complex.im_sum] at h
        simp only [c, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
            zero_add] at h
        rw [← h]; exact Finset.sum_congr rfl fun β _ => mul_comm _ _) ν hνcol hνd
    exact Complex.ext hre him
  have h1 := hreal (fun _ => (1 : ℝ))
  have hs_zero : ∀ ν : Nat.Partition (s * (n + 1)), n + 2 < (YoungDiagram.ofPartition ν).colLen 0 →
      ((schurPoly (YoungDiagram.ofPartition ν) (fun _ : Fin (n + 2) => (1 : ℝ)) : ℝ) : ℂ) = 0 := by
    intro ν hlt
    have htr0 := trace_diag_mul_tensorAction (d := n + 2) (fun _ => (1 : ℂ)) (centralIdempotent ν)
    rw [tensorMat_diagonal_one, Matrix.one_mul, ← centralProj,
      centralProj_eq_zero_of_lt_colLen ν hlt,
      Matrix.trace_zero] at htr0
    simp_rw [trace_spechtAct_centralIdempotent] at htr0
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at htr0
    have hsp := (mul_eq_zero.1 htr0.symm).resolve_right (spechtChar_one_ne_zero' ν)
    rw [show (fun _ : Fin (n + 2) => (1 : ℂ)) = (fun _ => ((1 : ℝ) : ℂ)) from rfl,
      schurPoly_ofReal] at hsp
    exact hsp
  have hsum_single : ∑ ν : Nat.Partition (s * (n + 1)),
        ((schurPoly (YoungDiagram.ofPartition ν) (fun _ : Fin (n + 2) => (1 : ℝ)) : ℝ) : ℂ) *
          LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν y) =
      ((schurPoly (YoungDiagram.ofPartition μ) (fun _ : Fin (n + 2) => (1 : ℝ)) : ℝ) : ℂ) *
        LinearMap.trace ℂ (spechtSpace μ) (spechtAct μ y) := by
    rw [Finset.sum_eq_single μ]
    · intro ν _ hνne
      by_cases hlt : n + 2 < (YoungDiagram.ofPartition ν).colLen 0
      · rw [hs_zero ν hlt, zero_mul]
      · rw [hzero_ne ν (not_lt.1 hlt) hνne, mul_zero]
    · simp
  rw [hsum_single] at h1
  have hsμ_ne : ((schurPoly (YoungDiagram.ofPartition μ) (fun _ : Fin (n +
    2) => (1 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have htr := trace_diag_mul_tensorAction (d := n + 2) (fun _ => (1 : ℂ)) (centralIdempotent μ)
    rw [tensorMat_diagonal_one, Matrix.one_mul, ← centralProj] at htr
    simp_rw [trace_spechtAct_centralIdempotent] at htr
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at htr
    have htr0 : Matrix.trace (centralProj (d := n + 2) μ) = 0 := by
      rw [htr, show (fun _ : Fin (n + 2) => (1 : ℂ)) = (fun _ => ((1 : ℝ) : ℂ)) from rfl,
        schurPoly_ofReal, h0, zero_mul]
    have hsq : Matrix.trace (centralProj (d := n + 2) μ) =
        ∑ f, ∑ g, star (centralProj (d := n + 2) μ f g) * centralProj (d := n + 2) μ f g := by
      have hidem : centralProj (d := n + 2) μ =
          (centralProj (d := n + 2) μ)ᴴ * centralProj (d := n + 2) μ := by
        rw [centralProj_isHermitian, centralProj, ← map_mul, centralIdempotent_mul_self]
      conv_lhs => rw [hidem]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
    rw [hsq] at htr0
    have hre0 := congrArg Complex.re htr0
    rw [Complex.zero_re, Complex.re_sum] at hre0
    simp_rw [Complex.re_sum, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre0
    have hcp0 : centralProj (d := n + 2) μ = 0 := by
      ext f g
      have h1' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 hre0 f (Finset.mem_univ f)
      have h2' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h1' g
        (Finset.mem_univ g)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 h2')
    have hfix : centralProj (d := n + 2) μ *ᵥ hwVec μ (n + 2) hμcol = hwVec μ (n + 2) hμcol := by
      have hcy : centralIdempotent μ * youngIdempotent μ = youngIdempotent μ := by
        have h1' : centralIdempotent μ * youngSymmetrizer μ = youngSymmetrizer μ := by
          have := centralIdempotent_mul_apply μ μ ⟨youngSymmetrizer μ, ⟨1, by simp⟩⟩
          simpa using this
        unfold youngIdempotent; rw [mul_smul_comm, h1']
      have hhw : hwVec μ (n + 2) hμcol =
          tensorAction (d := n + 2) (youngIdempotent μ) *ᵥ Pi.single (hwFill μ (n +
            2) hμcol) 1 := by
        funext f; simp [hwVec, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hhw, Matrix.mulVec_mulVec, centralProj, ← map_mul, hcy]
    rw [hcp0, Matrix.zero_mulVec] at hfix
    exact hwVec_ne_zero μ (n + 2) hμcol hfix.symm
  exact mul_left_cancel₀ hsμ_ne (by linear_combination h1)

/-- For any `z ∈ ℂ[S_a]` supported in `e_μ ℂ[S_a]` and `IsHorizStripOver μ ν`,
`Tr_{V^ν}(blockLeftAlg z * symIdemTail) = Tr_{V^μ}(z)`. -/
private theorem trace_blockLeftAlg_mul_symIdemTail_of_central {a N : ℕ} (ha : a ≤ N)
    (μ : Nat.Partition a) (ν : Nat.Partition N)
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition ν))
    (z : MonoidAlgebra ℂ (Perm (Fin a))) (hz : centralIdempotent μ * z = z) :
    LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (blockLeftAlg ha z * symIdemTail ha)) =
      LinearMap.trace ℂ (spechtSpace μ) (spechtAct μ z) := by
  set zavg := (a.factorial : ℂ)⁻¹ • ∑ σ : Perm (Fin a),
    MonoidAlgebra.single σ (1 : ℂ) * z * MonoidAlgebra.single σ⁻¹ (1 : ℂ)
  have htr_eq : LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (blockLeftAlg ha z *
    symIdemTail ha)) =
      LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (blockLeftAlg ha zavg * symIdemTail ha)) := by
    simp only [zavg, map_smul, map_sum, map_mul, blockLeftAlg_single, smul_mul_assoc,
      Finset.sum_mul, spechtAct_smul, spechtAct_sum, map_smul, map_sum]
    have hterm : ∀ σ : Perm (Fin a),
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν
          (MonoidAlgebra.single (blockPerm ha σ 1) 1 * blockLeftAlg ha z *
            MonoidAlgebra.single (blockPerm ha σ⁻¹ 1) 1 * symIdemTail ha)) =
        LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν (blockLeftAlg ha z * symIdemTail ha)) := by
      intro σ
      have hcomm : MonoidAlgebra.single (blockPerm ha σ⁻¹ 1) (1 : ℂ) * symIdemTail ha =
          symIdemTail ha * MonoidAlgebra.single (blockPerm ha σ⁻¹ 1) (1 : ℂ) := by
        rw [← blockLeftAlg_single, ← symIdemTail_mul_comm_blockLeftAlg]
      have h1 : MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) * blockLeftAlg ha z *
            MonoidAlgebra.single (blockPerm ha σ⁻¹ 1) 1 * symIdemTail ha =
          MonoidAlgebra.single (blockPerm ha σ 1) (1 : ℂ) * (blockLeftAlg ha z * symIdemTail ha) *
            MonoidAlgebra.single (blockPerm ha σ⁻¹ 1) 1 := by
        rw [mul_assoc (MonoidAlgebra.single (blockPerm ha σ 1) 1 * blockLeftAlg ha z), hcomm,
          ← mul_assoc,
          mul_assoc (MonoidAlgebra.single (blockPerm ha σ 1) 1)]
      rw [h1, spechtAct_mul, spechtAct_mul, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
        ← spechtAct_mul, MonoidAlgebra.single_mul_single, mul_one, blockPerm_mul, inv_mul_cancel,
        mul_one, blockPerm_one, show MonoidAlgebra.single (1 : Perm (Fin N)) (1 : ℂ) = 1 from rfl,
        spechtAct_one, LinearMap.id_comp]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)),
        one_mul]
  have hzavg : zavg = (LinearMap.trace ℂ (spechtSpace μ) (spechtAct μ z) / spechtChar μ 1) •
      centralIdempotent μ := by
    have hhor' : IsHorizStripOver (YoungDiagram.ofPartition μ) (YoungDiagram.ofPartition μ) :=
      ⟨le_rfl, fun _ hx => by simp at hx⟩
    have hsym1 : symIdemTail (le_rfl : a ≤ a) = 1 := by
      unfold symIdemTail
      have huniv : (Finset.univ : Finset (Perm (Fin (a - a)))) = {1} := by
        ext τ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext i; exact absurd i.isLt (by omega)
      have hf0 : ((a - a).factorial : ℂ) = 1 := by rw [Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one]
      rw [huniv, Finset.sum_singleton, hf0, inv_one, one_smul, blockPerm_one]; rfl
    have hbp_id : ∀ τ : Perm (Fin a), blockPerm (le_rfl : a ≤ a) τ 1 = τ := fun τ => by
      ext i
      have hi : i = blockEquiv (le_rfl : a ≤ a) (Sum.inl i) := by ext; simp [blockEquiv]
      conv_lhs => rw [hi, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      simp [blockEquiv]
    have hblk_id : ∀ x : MonoidAlgebra ℂ (Perm (Fin a)), blockLeftAlg (le_rfl : a ≤ a) x = x := by
      intro x
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => rw [map_add, h₁, h₂]
      | single σ r => rw [blockLeftAlg_single, hbp_id]
    have hF_eq : blockLeftAlg (le_rfl : a ≤ a) (centralIdempotent μ) * centralIdempotent μ *
        symIdemTail (le_rfl : a ≤ a) = centralIdempotent μ := by
      rw [hblk_id, hsym1, mul_one, centralIdempotent_mul_self]
    have hcomm : ∀ σ : Perm (Fin a),
        MonoidAlgebra.single (blockPerm (le_rfl : a ≤ a) σ 1) (1 : ℂ) * zavg =
          zavg * MonoidAlgebra.single (blockPerm (le_rfl : a ≤ a) σ 1) (1 : ℂ) := by
      intro σ
      rw [hbp_id σ]
      simp only [zavg, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
      simp only [Equiv.coe_mulLeft, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
      rw [mul_assoc _ _ (MonoidAlgebra.single σ 1), MonoidAlgebra.single_mul_single, mul_one,
        _root_.mul_inv_rev, mul_assoc τ⁻¹ σ⁻¹ σ, inv_mul_cancel, mul_one]
    have hFz : centralIdempotent μ * zavg = zavg := by
      simp only [zavg, mul_smul_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← centralIdempotent_mul_comm μ,
        mul_assoc (MonoidAlgebra.single σ 1), hz]
    have hzF : zavg * centralIdempotent μ = zavg := by
      rw [centralIdempotent_mul_comm, hFz]
    have hmul1 := multiplicity_one_avgBlockLeft (le_rfl : a ≤ a) μ μ hhor' zavg
      (by rwa [hF_eq]) (by rwa [hF_eq]) hcomm
    rw [hF_eq] at hmul1
    have htrz : LinearMap.trace ℂ (spechtSpace μ) (spechtAct μ zavg) =
        LinearMap.trace ℂ (spechtSpace μ) (spechtAct μ z) := by
      simp only [zavg, spechtAct_smul, spechtAct_sum, map_smul, map_sum]
      have ht : ∀ σ : Perm (Fin a),
          LinearMap.trace ℂ (spechtSpace μ) (spechtAct μ
            (MonoidAlgebra.single σ 1 * z * MonoidAlgebra.single σ⁻¹ 1)) =
          LinearMap.trace ℂ (spechtSpace μ) (spechtAct μ z) := fun σ => by
        rw [spechtAct_mul, spechtAct_mul, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
          ← spechtAct_mul, MonoidAlgebra.single_mul_single, mul_one, inv_mul_cancel,
          show MonoidAlgebra.single (1 : Perm (Fin a)) (1 : ℂ) = 1 from rfl, spechtAct_one,
          LinearMap.id_comp]
      simp_rw [ht]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)), one_mul]
    rw [htrz] at hmul1
    exact hmul1
  rw [htr_eq, hzavg, map_smul, smul_mul_assoc, spechtAct_smul, map_smul, smul_eq_mul,
    trace_blockLeftAlg_centralIdempotent_mul_symIdemTail ha μ ν, ite_eq_left hhor,
    div_mul_cancel₀ _ (spechtChar_one_ne_zero' μ)]

/-- Per-sector multiplicity-one diagonalization for `dual_multiplicity_one_diag`:
for each `ν ⊢ s(n+1) + (n+2)`, `tensorAction (Pγ * centralIdempotent ν) * Q * tensorAction (Pγ
* centralIdempotent ν)`
is a scalar multiple of `tensorAction (Pγ * centralIdempotent ν)`. -/
private theorem dual_anti_mul {n s : ℕ} (μc : Nat.Partition (s * (n + 1)))
    (x y : MonoidAlgebra ℂ (Perm (Fin s))) :
    let c : ℂ := ((n + 1).factorial : ℂ) ^ s
    let antiX := centralIdempotent μc * (c⁻¹ • (blkAlg (n := n) x * antiS (s := s) (n := n)))
    let antiY := centralIdempotent μc * (c⁻¹ • (blkAlg (n := n) y * antiS (s := s) (n := n)))
    let antiXY := centralIdempotent μc *
      (c⁻¹ • (blkAlg (n := n) (x * y) * antiS (s := s) (n := n)))
    antiX * antiY = antiXY := by
  intro c antiX antiY antiXY
  have hc_ne : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  simp only [antiX, antiY, antiXY, mul_smul_comm, smul_mul_assoc, smul_smul]
  calc (c⁻¹ * c⁻¹) • (centralIdempotent μc * (blkAlg (n := n) x * antiS (s := s) (n := n)) *
          (centralIdempotent μc * (blkAlg (n := n) y * antiS (s := s) (n := n))))
      = (c⁻¹ * c⁻¹) • ((centralIdempotent μc * centralIdempotent μc) *
          ((blkAlg (n := n) x * blkAlg (n := n) y) *
            (antiS (s := s) (n := n) * antiS (s := s) (n := n)))) := by
        congr 1
        calc centralIdempotent μc * (blkAlg x * antiS) *
                (centralIdempotent μc * (blkAlg y * antiS))
            = centralIdempotent μc * ((blkAlg x * antiS) * centralIdempotent μc) *
                (blkAlg y * antiS) := by simp only [mul_assoc]
          _ = (centralIdempotent μc * centralIdempotent μc) *
                ((blkAlg x * antiS) * (blkAlg y * antiS)) := by
              rw [centralIdempotent_mul_comm μc]; simp only [mul_assoc]
          _ = (centralIdempotent μc * centralIdempotent μc) *
                ((blkAlg x * blkAlg y) * (antiS * antiS)) := by
              congr 1
              calc blkAlg x * antiS * (blkAlg y * antiS)
                  = blkAlg x * (antiS * blkAlg y) * antiS := by
                    simp only [mul_assoc]
                _ = blkAlg x * blkAlg y * (antiS * antiS) := by
                    rw [← blkAlg_mul_antiS_comm]; simp only [mul_assoc]
    _ = c⁻¹ • (centralIdempotent μc * (blkAlg (n := n) (x * y) * antiS (s := s) (n := n))) := by
        rw [centralIdempotent_mul_self, ← map_mul, antiS_mul_antiS,
          mul_smul_comm, mul_smul_comm, smul_smul, show c⁻¹ * c⁻¹ * c = c⁻¹ by field_simp [hc_ne]]

private theorem dual_anti_commutes_with_blocks {n s : ℕ} (γ : Nat.Partition s)
    (μc : Nat.Partition (s * (n + 1))) :
    let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
    let c : ℂ := ((n + 1).factorial : ℂ) ^ s
    let e_anti := centralIdempotent μc *
      (c⁻¹ • (blkAlg (n := n) (centralIdempotent γ) * antiS (s := s) (n := n)))
    let Pγ := blockLeftAlg ha e_anti * symIdemTail ha
    (∀ σ : Perm (Fin s),
      MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) =
        blockLeftAlg ha (blkAlg (n := n) (MonoidAlgebra.single σ (1 : ℂ)))) →
    ∀ σ : Perm (Fin s),
      MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) * Pγ =
        Pγ * MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) := by
  intro ha c e_anti Pγ hblk_single σ
  rw [hblk_single]
  have he_comm : blkAlg (n := n) (MonoidAlgebra.single σ (1 : ℂ)) * e_anti =
      e_anti * blkAlg (n := n) (MonoidAlgebra.single σ (1 : ℂ)) := by
    simp only [e_anti, mul_smul_comm, smul_mul_assoc]
    congr 1
    calc blkAlg (MonoidAlgebra.single σ 1) * (centralIdempotent μc *
      (blkAlg (centralIdempotent γ) * antiS))
        = (blkAlg (MonoidAlgebra.single σ 1) * centralIdempotent μc) *
          (blkAlg (centralIdempotent γ) * antiS) := by
          simp only [mul_assoc]
      _ = centralIdempotent μc * ((blkAlg (MonoidAlgebra.single σ 1) *
        blkAlg (centralIdempotent γ)) * antiS) := by
          rw [centralIdempotent_mul_comm μc]; simp only [mul_assoc]
      _ = centralIdempotent μc * (blkAlg (centralIdempotent γ) *
        (blkAlg (MonoidAlgebra.single σ 1) * antiS)) := by
          rw [← map_mul, centralIdempotent_mul_comm γ, map_mul]; simp only [mul_assoc]
      _ = centralIdempotent μc * (blkAlg (centralIdempotent γ) * antiS) *
        blkAlg (MonoidAlgebra.single σ 1) := by
          rw [blkAlg_mul_antiS_comm]; simp only [mul_assoc]
  simp only [Pγ]
  rw [← mul_assoc, ← map_mul, he_comm, map_mul, mul_assoc (blockLeftAlg ha e_anti),
    ← symIdemTail_mul_comm_blockLeftAlg, ← mul_assoc]

private theorem trace_dual_young_block {n s : ℕ} (γ : Nat.Partition s)
    (hγcol : (YoungDiagram.ofPartition γ).colLen 0 ≤ n + 2)
    (μc : Nat.Partition (s * (n + 1)))
    (hμc_eq : YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2))
    (ν : Nat.Partition (s * (n + 1) + (n + 2)))
    (hhor : IsHorizStripOver (YoungDiagram.ofPartition μc) (YoungDiagram.ofPartition ν))
    (hcy_mul : centralIdempotent γ * youngIdempotent γ = youngIdempotent γ) :
    let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
    let c : ℂ := ((n + 1).factorial : ℂ) ^ s
    let y_anti := centralIdempotent μc *
      (c⁻¹ • (blkAlg (n := n) (youngIdempotent γ) * antiS (s := s) (n := n)))
    let Yν := blockLeftAlg ha y_anti * symIdemTail ha * centralIdempotent ν
    LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν Yν) = 1 := by
  intro ha c y_anti Yν
  have hc_ne : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hY_re : spechtAct ν Yν = spechtAct ν (blockLeftAlg ha y_anti * symIdemTail ha) := by
    simp only [Yν, spechtAct_mul, spechtAct_centralIdempotent, ↓reduceIte, one_smul,
      LinearMap.comp_id]
  rw [hY_re, trace_blockLeftAlg_mul_symIdemTail_of_central ha μc ν hhor y_anti (by
    simp only [y_anti, ← mul_assoc, centralIdempotent_mul_self])]
  have hcy_tr : LinearMap.trace ℂ (spechtSpace μc) (spechtAct μc y_anti) =
      c⁻¹ * LinearMap.trace ℂ (spechtSpace μc)
        (spechtAct μc (blkAlg (n := n) (youngIdempotent γ) * antiS (s := s) (n := n))) := by
    simp only [y_anti, spechtAct_mul, spechtAct_centralIdempotent, ↓reduceIte, one_smul,
      LinearMap.id_comp, spechtAct_smul, map_smul, smul_eq_mul]
  rw [hcy_tr, trace_spechtAct_blkAlg_mul_antiS γ hγcol (youngIdempotent γ) hcy_mul μc hμc_eq]
  have htr_yg : LinearMap.trace ℂ (spechtSpace γ) (spechtAct γ (youngIdempotent γ)) = 1 := by
    have hch := congrArg (fun x => LinearMap.trace ℂ (spechtSpace γ) (spechtAct γ x))
      (avg_conj_youngIdempotent γ)
    simp only [spechtAct_smul, spechtAct_sum, map_smul, map_sum,
      trace_spechtAct_centralIdempotent, ↓reduceIte, smul_eq_mul] at hch
    have hinv : ∀ σ : Perm (Fin s),
        LinearMap.trace ℂ (spechtSpace γ) (spechtAct γ
          (MonoidAlgebra.single σ 1 * youngIdempotent γ * MonoidAlgebra.single σ⁻¹ 1)) =
        LinearMap.trace ℂ (spechtSpace γ) (spechtAct γ (youngIdempotent γ)) := fun σ => by
      rw [spechtAct_mul, spechtAct_mul, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
        ← spechtAct_mul, MonoidAlgebra.single_mul_single, mul_one, inv_mul_cancel,
        show MonoidAlgebra.single (1 : Perm (Fin s)) (1 : ℂ) = 1 from rfl, spechtAct_one,
        LinearMap.id_comp]
    simp_rw [hinv] at hch
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)), one_mul,
      inv_mul_cancel₀ (spechtChar_one_ne_zero' γ)] at hch
    exact hch
  rw [htr_yg, mul_one, inv_mul_cancel₀ hc_ne]

private theorem symmetrized_block_mul {a b : ℕ} (ν : Nat.Partition (a + b))
    (x y : MonoidAlgebra ℂ (Perm (Fin a))) (hxy : x * y = y) :
    let ha := Nat.le_add_right a b
    (blockLeftAlg ha x * symIdemTail ha * centralIdempotent ν) *
      (blockLeftAlg ha y * symIdemTail ha * centralIdempotent ν) =
      blockLeftAlg ha y * symIdemTail ha * centralIdempotent ν := by
  intro ha
  rw [mul_three_mul_three (blockLeftAlg ha x) (blockLeftAlg ha y)
    (symIdemTail ha) (symIdemTail ha) (centralIdempotent ν) (centralIdempotent ν)
    (symIdemTail_mul_comm_blockLeftAlg ha y) (centralIdempotent_mul_comm ν _).symm
    (centralIdempotent_mul_comm ν _).symm,
    ← map_mul, hxy, centralIdempotent_mul_self, symIdemTail_mul_self]

private theorem tensor_action_block_average {n s : ℕ}
    (ν : Nat.Partition (s * (n + 1) + (n + 2)))
    (Fν z : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1) + (n + 2)))))
    (Q : Matrix (Fin (s * (n + 1) + (n + 2)) → Fin (n + 2))
      (Fin (s * (n + 1) + (n + 2)) → Fin (n + 2)) ℂ)
    (hFν_c : Fν * centralIdempotent ν = Fν)
    (hz : centralProj (d := n + 2) ν * Q * centralProj ν = tensorAction z) :
    let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
    (∀ σ : Perm (Fin s),
      permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ) 1) * Q =
        Q * permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ) 1)) →
    (∀ σ : Perm (Fin s), MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) * Fν =
      Fν * MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ)) →
    let avgS : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1) + (n + 2)))) →
        MonoidAlgebra ℂ (Perm (Fin (s * (n + 1) + (n + 2)))) :=
      fun X => (s.factorial : ℂ)⁻¹ • ∑ σ : Perm (Fin s),
        MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) * X *
          MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ⁻¹) 1) (1 : ℂ)
    let X := avgS (Fν * z * Fν)
    tensorAction (d := n + 2) X = tensorAction (d := n + 2) Fν * Q * tensorAction Fν := by
  intro ha hQblk hFν_comm avgS X
  have hFzF : tensorAction (d := n + 2) (Fν * z * Fν) =
      tensorAction (d := n + 2) Fν * Q * tensorAction (d := n + 2) Fν := by
    have hc_Fν : centralIdempotent ν * Fν = Fν := by
      rw [← centralIdempotent_mul_comm, hFν_c]
    calc tensorAction (d := n + 2) (Fν * z * Fν)
        = tensorAction Fν * (tensorAction z * tensorAction Fν) := by
          simp only [map_mul, Matrix.mul_assoc]
      _ = tensorAction Fν * (centralProj ν * Q * centralProj ν * tensorAction Fν) := by
          rw [← hz]
      _ = (tensorAction Fν * centralProj ν) * Q * (centralProj ν * tensorAction Fν) := by
          simp only [Matrix.mul_assoc]
      _ = tensorAction Fν * Q * tensorAction Fν := by
          rw [centralProj, ← map_mul, ← map_mul, hFν_c, hc_Fν]
  simp only [X, avgS, map_smul, map_sum, map_mul, tensorAction_single, one_smul, hFzF]
  have hinv : ∀ σ : Perm (Fin s),
      permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ) 1) *
        (tensorAction (d := n + 2) Fν * Q * tensorAction (d := n + 2) Fν) *
        permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ⁻¹) 1) =
      tensorAction (d := n + 2) Fν * Q * tensorAction (d := n + 2) Fν := by
    intro σ
    have hFc : permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ) 1) *
        tensorAction (d := n + 2) Fν =
        tensorAction (d := n + 2) Fν *
          permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ) 1) := by
      have := congrArg (tensorAction (d := n + 2)) (hFν_comm σ)
      simpa only [map_mul, tensorAction_single, one_smul] using this
    have hmul1 : permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ) 1) *
        permTensorMat (d := n + 2) (blockPerm ha (blkPerm (n := n) σ⁻¹) 1) = 1 := by
      rw [← permTensorMat_mul, blockPerm_mul, mul_one,
        show blkPerm (n := n) σ * blkPerm (n := n) σ⁻¹ = 1 from by
          change blkHom σ * blkHom σ⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one],
        blockPerm_one, permTensorMat_one]
    calc permTensorMat (blockPerm ha (blkPerm σ) 1) * (tensorAction Fν * Q *
      tensorAction Fν) *
          permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1)
        = (permTensorMat (blockPerm ha (blkPerm σ) 1) * tensorAction Fν) * Q *
          tensorAction Fν *
          permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1) := by simp only [Matrix.mul_assoc]
      _ = tensorAction Fν * (permTensorMat (blockPerm ha (blkPerm σ) 1) * Q) *
        tensorAction Fν *
          permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1) :=
            by rw [hFc]; simp only [Matrix.mul_assoc]
      _ = tensorAction Fν * Q * (permTensorMat (blockPerm ha (blkPerm σ) 1) *
        tensorAction Fν) *
          permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1) :=
            by rw [hQblk σ]; simp only [Matrix.mul_assoc]
      _ = (tensorAction Fν * Q * tensorAction Fν) *
          (permTensorMat (blockPerm ha (blkPerm σ) 1) *
            permTensorMat (blockPerm ha (blkPerm σ⁻¹) 1)) := by
          rw [hFc]; simp only [Matrix.mul_assoc]
      _ = tensorAction Fν * Q * tensorAction Fν := by rw [hmul1, Matrix.mul_one]
  simp_rw [hinv]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)), one_smul]

private theorem scalar_eq_from_specht_block {N : ℕ} (ν : Nat.Partition N)
    (X Fν : MonoidAlgebra ℂ (Perm (Fin N))) (cν : ℂ)
    (hFX : Fν * X = X) (hFν_c : Fν * centralIdempotent ν = Fν)
    (hXcF_ν : spechtAct ν (X - cν • Fν) = 0) : X - cν • Fν = 0 := by
  classical
  refine eq_zero_of_spechtAct_eq_zero (X - cν • Fν) fun β => ?_
  by_cases hβ : β = ν
  · subst hβ; exact hXcF_ν
  · have hFβ : spechtAct β Fν = 0 := by
      rw [← hFν_c, spechtAct_mul, spechtAct_centralIdempotent, ite_eq_right (Ne.symm hβ),
        zero_smul, LinearMap.comp_zero]
    have hXβ : spechtAct β X = 0 := by rw [← hFX, spechtAct_mul, hFβ, LinearMap.zero_comp]
    rw [spechtAct_sub, spechtAct_smul β cν Fν, hXβ, hFβ, smul_zero]
    exact LinearMap.ext fun _ => by simp

private theorem scalar_on_young_block {N : ℕ} (ν : Nat.Partition N)
    (X Yν Fν : MonoidAlgebra ℂ (Perm (Fin N))) (hY_idem : Yν * Yν = Yν)
    (htrY : LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν Yν) = 1)
    (hXY_comm : Yν * X = X * Yν) (hFY_eq : Fν * Yν = Yν) :
    ∃ cν : ℂ, spechtAct ν ((X - cν • Fν) * Yν) = 0 := by
  classical
  have hP_idem : spechtAct ν Yν ∘ₗ spechtAct ν Yν = spechtAct ν Yν := by
    rw [← spechtAct_mul, hY_idem]
  have hdim1 : Module.finrank ℂ (LinearMap.range (spechtAct ν Yν)) = 1 := by
    have h := finrank_range_eq_trace_of_idempotent (spechtAct ν Yν) hP_idem
    rw [htrY] at h; exact Nat.cast_injective (R := ℂ) (by simpa using h)
  have hY_ne : spechtAct ν Yν ≠ 0 := by
    intro h0; rw [h0, map_zero] at htrY; exact zero_ne_one htrY
  obtain ⟨w0, hw0⟩ : ∃ w0 : spechtSpace ν, spechtAct ν Yν w0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hY_ne (LinearMap.ext hall)
  let v0 : LinearMap.range (spechtAct ν Yν) := ⟨spechtAct ν Yν w0, ⟨w0, rfl⟩⟩
  have hv0 : v0 ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  have hv0_span : ∀ w : LinearMap.range (spechtAct ν Yν), ∃ c : ℂ, c • v0 = w :=
    (finrank_eq_one_iff_of_ne_zero' v0 hv0).1 hdim1
  have hXv0_mem : spechtAct ν X v0.val ∈ LinearMap.range (spechtAct ν Yν) := by
    obtain ⟨w, hw⟩ := v0.property
    refine ⟨spechtAct ν X w, ?_⟩
    rw [← hw, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← spechtAct_mul,
      ← spechtAct_mul, hXY_comm]
  obtain ⟨cν, hcν⟩ := hv0_span ⟨spechtAct ν X v0.val, hXv0_mem⟩
  refine ⟨cν, ?_⟩
  apply LinearMap.ext; intro w
  simp only [LinearMap.zero_apply, spechtAct_mul, LinearMap.comp_apply]
  obtain ⟨a0, ha0⟩ := hv0_span ⟨spechtAct ν Yν w, ⟨w, rfl⟩⟩
  have hYw : spechtAct ν Yν w = a0 • v0.val := (congrArg Subtype.val ha0).symm
  have hF_v0 : spechtAct ν Fν v0.val = v0.val := by
    obtain ⟨w1, hw1⟩ := v0.property
    rw [← hw1, ← LinearMap.comp_apply, ← spechtAct_mul, hFY_eq]
  have hXv0 : spechtAct ν X v0.val = cν • v0.val := congrArg Subtype.val hcν.symm
  rw [hYw, spechtAct_sub, spechtAct_smul ν cν Fν, LinearMap.sub_apply, LinearMap.smul_apply,
    map_smul, map_smul, hXv0, hF_v0, smul_comm, sub_self]

private theorem nonhorizontal_block_vanishes {a b : ℕ}
    (μc : Nat.Partition a) (ν : Nat.Partition (a + b))
    (hhor : ¬ IsHorizStripOver (YoungDiagram.ofPartition μc) (YoungDiagram.ofPartition ν)) :
    let ha := Nat.le_add_right a b
    blockLeftAlg ha (centralIdempotent μc) * centralIdempotent ν * symIdemTail ha = 0 := by
  intro ha
  classical
  set E := blockLeftAlg ha (centralIdempotent μc) * centralIdempotent ν * symIdemTail ha
  have hE_idem : E * E = E := by
    simp only [E]
    rw [mul_three_mul_three _ _ _ _ _ _ (centralIdempotent_mul_comm ν _).symm
      (symIdemTail_mul_comm_blockLeftAlg ha _) (centralIdempotent_mul_comm ν _),
      ← map_mul, centralIdempotent_mul_self, centralIdempotent_mul_self, symIdemTail_mul_self]
  have hE_star : starAlg E = E := by
    have hEe : E = (blockLeftAlg ha (centralIdempotent μc) * symIdemTail ha) *
      centralIdempotent ν := by
      simp only [E, mul_assoc, ← centralIdempotent_mul_comm]
    rw [hEe, starAlg_mul, starAlg_mul, starAlg_centralIdempotent, starAlg_symIdemTail,
      starAlg_blockLeftAlg, starAlg_centralIdempotent, symIdemTail_mul_comm_blockLeftAlg,
      ← centralIdempotent_mul_comm]
  refine eq_zero_of_herm_idem_of_trace_zero E hE_idem hE_star fun β => ?_
  have hEe : E = (blockLeftAlg ha (centralIdempotent μc) * symIdemTail ha) *
    centralIdempotent ν := by
    simp only [E, mul_assoc, ← centralIdempotent_mul_comm]
  rw [hEe, spechtAct_mul, spechtAct_centralIdempotent]
  by_cases hβ : ν = β
  · subst hβ; rw [ite_eq_left rfl, one_smul, LinearMap.comp_id,
      trace_blockLeftAlg_centralIdempotent_mul_symIdemTail, ite_eq_right hhor]
  · rw [ite_eq_right hβ, zero_smul, LinearMap.comp_zero, map_zero]

private noncomputable def dualBlockAverage {n s : ℕ}
    (X : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1) + (n + 2))))) :
    MonoidAlgebra ℂ (Perm (Fin (s * (n + 1) + (n + 2)))) :=
  let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
  (s.factorial : ℂ)⁻¹ • ∑ σ : Perm (Fin s),
    MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) * X *
      MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ⁻¹) 1) (1 : ℂ)

private theorem average_dual_young_block {n s : ℕ} (γ : Nat.Partition s)
    (Fν Yν : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1) + (n + 2))))) :
    let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
    (∀ σ : Perm (Fin s), MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) =
      blockLeftAlg ha (blkAlg (n := n) (MonoidAlgebra.single σ (1 : ℂ)))) →
    (∀ σ : Perm (Fin s), MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) * Fν =
      Fν * MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ)) →
    Yν = blockLeftAlg ha (blkAlg (n := n) (youngIdempotent γ)) * Fν →
    blockLeftAlg ha (blkAlg (n := n) (centralIdempotent γ)) * Fν = Fν →
    dualBlockAverage (n := n) (s := s) Yν = (spechtChar γ 1)⁻¹ • Fν := by
  intro ha hblk_single hFν_comm hY_fac hF_fac
  classical
  have havg_y : (s.factorial : ℂ)⁻¹ • ∑ σ : Perm (Fin s),
        MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) *
          blockLeftAlg ha (blkAlg (n := n) (youngIdempotent γ)) *
          MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ⁻¹) 1) (1 : ℂ) =
      (spechtChar γ 1)⁻¹ • blockLeftAlg ha (blkAlg (n := n) (centralIdempotent γ)) := by
    have h1 := congrArg (fun u => blockLeftAlg ha (blkAlg (n :=
      n) u)) (avg_conj_youngIdempotent γ)
    simp only [map_smul, map_sum, map_mul, ← hblk_single] at h1
    exact h1
  simp only [dualBlockAverage, hY_fac]
  have hpull : ∑ σ : Perm (Fin s),
        MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) *
          (blockLeftAlg ha (blkAlg (n := n) (youngIdempotent γ)) * Fν) *
          MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ⁻¹) 1) (1 : ℂ) =
      (∑ σ : Perm (Fin s),
        MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) *
          blockLeftAlg ha (blkAlg (n := n) (youngIdempotent γ)) *
          MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ⁻¹) 1) (1 : ℂ)) * Fν := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    calc MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1 *
            (blockLeftAlg ha (blkAlg (youngIdempotent γ)) * Fν) *
            MonoidAlgebra.single (blockPerm ha (blkPerm σ⁻¹) 1) 1
        = MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1 *
            blockLeftAlg ha (blkAlg (youngIdempotent γ)) *
            (Fν * MonoidAlgebra.single (blockPerm ha (blkPerm σ⁻¹) 1) 1) := by
          simp only [mul_assoc]
      _ = MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1 *
            blockLeftAlg ha (blkAlg (youngIdempotent γ)) *
            MonoidAlgebra.single (blockPerm ha (blkPerm σ⁻¹) 1) 1 * Fν := by
          rw [← hFν_comm σ⁻¹]; simp only [mul_assoc]
  rw [hpull, ← smul_mul_assoc, havg_y, smul_mul_assoc, hF_fac]

private theorem dual_average_eq_on_specht_space {n s : ℕ} (γ : Nat.Partition s)
    (ν : Nat.Partition (s * (n + 1) + (n + 2)))
    (Fν Yν X : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1) + (n + 2))))) (cν : ℂ)
    (hFν_idem : Fν * Fν = Fν) (hXF : X * Fν = X)
    (hXY_eq : spechtAct ν ((X - cν • Fν) * Yν) = 0)
    (havgY : dualBlockAverage (n := n) (s := s) Yν = (spechtChar γ 1)⁻¹ • Fν) :
    let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
    (∀ σ : Perm (Fin s), MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) * Fν =
      Fν * MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ)) →
    (∀ σ : Perm (Fin s), MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) * X =
      X * MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ)) →
    spechtAct ν (X - cν • Fν) = 0 := by
  intro ha hFν_comm hX_comm
  classical
  let avgS := dualBlockAverage (n := n) (s := s)
  change avgS Yν = _ at havgY
  have havg0 : spechtAct ν (avgS ((X - cν • Fν) * Yν)) = 0 := by
    simp only [avgS, dualBlockAverage, spechtAct_smul, spechtAct_sum]
    have ht : ∀ σ : Perm (Fin s),
        spechtAct ν (MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) 1 *
          ((X - cν • Fν) * Yν) *
          MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ⁻¹) 1) 1) = 0 := fun σ => by
      rw [spechtAct_mul, spechtAct_mul, hXY_eq, LinearMap.comp_zero, LinearMap.zero_comp]
    simp [ht]
  have hcomm_sub : ∀ σ : Perm (Fin s),
      MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) * (X - cν • Fν) =
        (X - cν • Fν) * MonoidAlgebra.single (blockPerm ha (blkPerm (n :=
          n) σ) 1) (1 : ℂ) := fun σ => by
    rw [mul_sub, sub_mul, hX_comm σ, mul_smul_comm, hFν_comm σ, ← smul_mul_assoc]
  have hpull : avgS ((X - cν • Fν) * Yν) = (X - cν • Fν) * avgS Yν := by
    simp only [avgS, dualBlockAverage, mul_smul_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    calc MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1 * ((X - cν • Fν) * Yν) *
            MonoidAlgebra.single (blockPerm ha (blkPerm σ⁻¹) 1) 1
        = (MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1 * (X - cν • Fν)) * Yν *
            MonoidAlgebra.single (blockPerm ha (blkPerm σ⁻¹) 1) 1 := by simp only [mul_assoc]
      _ = (X - cν • Fν) * (MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1 * Yν *
            MonoidAlgebra.single (blockPerm ha (blkPerm σ⁻¹) 1) 1) := by
          rw [hcomm_sub σ]; simp only [mul_assoc]
  rw [hpull, havgY, mul_smul_comm, sub_mul, hXF, smul_mul_assoc, hFν_idem,
    spechtAct_smul] at havg0
  exact (smul_eq_zero.1 havg0).resolve_left (inv_ne_zero (spechtChar_one_ne_zero' γ))

private theorem dualBlockAverage_commutes {n s : ℕ}
    (z : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1) + (n + 2))))) :
    let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
    ∀ σ : Perm (Fin s),
      MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) *
        dualBlockAverage (n := n) (s := s) z =
      dualBlockAverage (n := n) (s := s) z *
        MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) := by
  intro ha σ
  classical
  simp only [dualBlockAverage, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  have h1 : blkPerm (n := n) σ * blkPerm (n := n) τ = blkPerm (n := n) (σ * τ) := by
    change blkHom σ * blkHom τ = blkHom (σ * τ); exact (map_mul blkHom σ τ).symm
  have h2 : blkPerm (n := n) (σ * τ)⁻¹ * blkPerm (n := n) σ = blkPerm (n := n) τ⁻¹ := by
    change blkHom (σ * τ)⁻¹ * blkHom σ = blkHom τ⁻¹
    rw [← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
  change MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1 *
      (MonoidAlgebra.single (blockPerm ha (blkPerm τ) 1) 1 * z *
        MonoidAlgebra.single (blockPerm ha (blkPerm τ⁻¹) 1) 1) =
    MonoidAlgebra.single (blockPerm ha (blkPerm (σ * τ)) 1) 1 * z *
      MonoidAlgebra.single (blockPerm ha (blkPerm (σ * τ)⁻¹) 1) 1 *
      MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1
  rw [← mul_assoc (MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1),
    ← mul_assoc (MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1),
    MonoidAlgebra.single_mul_single, mul_one, blockPerm_mul, mul_one, h1,
    mul_assoc (MonoidAlgebra.single (blockPerm ha (blkPerm (σ * τ)) 1) 1 * z),
    MonoidAlgebra.single_mul_single, mul_one, blockPerm_mul, mul_one, h2]

private theorem dual_multiplicity_one_block {n s : ℕ} (γ : Nat.Partition s) (hγcol :
    (YoungDiagram.ofPartition γ).colLen 0 ≤ n + 2) (μc : Nat.Partition (s * (n + 1))) (hμc_eq :
    YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2)) (Q : Matrix
    (Fin (s * (n + 1) + (n + 2)) → Fin (n + 2)) (Fin (s * (n + 1) + (n + 2)) → Fin (n + 2)) ℂ)
    (hQU : ∀ U : Matrix.unitaryGroup (Fin (n + 2)) ℂ, tensorMat (fun _ : Fin (s * (n + 1) + (n +
    2)) => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) * Q = Q * tensorMat (fun _ : Fin (s * (n +
    1) + (n + 2)) => (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ))) (hQblk : ∀ σ : Perm (Fin s),
    permTensorMat (d := n + 2) (blockPerm (Nat.le_add_right (s * (n + 1)) (n + 2)) (blkPerm (n :=
    n) σ) 1) * Q = Q * permTensorMat (d := n + 2) (blockPerm (Nat.le_add_right (s * (n + 1)) (n +
    2)) (blkPerm (n := n) σ) 1)) (ν : Nat.Partition (s * (n + 1) + (n + 2))) :
    let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
    let c : ℂ := ((n + 1).factorial : ℂ) ^ s
    let e_anti := centralIdempotent μc * (c⁻¹ • (blkAlg (n := n) (centralIdempotent γ) *
      antiS (s := s) (n := n)))
    let Pγ := blockLeftAlg ha e_anti * symIdemTail ha
    ∃ cν : ℂ, tensorAction (d := n + 2) (Pγ * centralIdempotent ν) * Q * tensorAction (d := n + 2)
      (Pγ * centralIdempotent ν) = cν • tensorAction (d := n + 2) (Pγ * centralIdempotent ν) := by
  classical
  intro ha c e_anti Pγ
  set y_anti : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1)))) :=
    centralIdempotent μc * (c⁻¹ • (blkAlg (n := n) (youngIdempotent γ) * antiS (s := s) (n := n)))
  have hcy_mul : centralIdempotent γ * youngIdempotent γ = youngIdempotent γ := by
    have h1 : centralIdempotent γ * youngSymmetrizer γ = youngSymmetrizer γ := by
      have := centralIdempotent_mul_apply γ γ ⟨youngSymmetrizer γ, ⟨1, by simp⟩⟩
      simpa using this
    unfold youngIdempotent; rw [mul_smul_comm, h1]
  have he_idem : e_anti * e_anti = e_anti := by
    simpa only [centralIdempotent_mul_self] using
      dual_anti_mul μc (centralIdempotent γ) (centralIdempotent γ)
  have hy_idem : y_anti * y_anti = y_anti := by
    simpa only [youngIdempotent_mul_self] using
      dual_anti_mul μc (youngIdempotent γ) (youngIdempotent γ)
  have he_y : e_anti * y_anti = y_anti := by
    simpa only [hcy_mul] using dual_anti_mul μc (centralIdempotent γ) (youngIdempotent γ)
  let avgS := dualBlockAverage (n := n) (s := s)
  have hblk_single : ∀ σ : Perm (Fin s),
      MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) =
        blockLeftAlg ha (blkAlg (n := n) (MonoidAlgebra.single σ (1 : ℂ))) := fun σ => by
    rw [show blkAlg (n := n) (MonoidAlgebra.single σ (1 : ℂ)) =
      MonoidAlgebra.single (blkPerm (n := n) σ) 1 by
      simp [blkAlg, blkHom], blockLeftAlg_single]
  have hPγ_comm : ∀ σ : Perm (Fin s), MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1)
    (1 : ℂ) * Pγ = Pγ * MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) :=
    dual_anti_commutes_with_blocks γ μc hblk_single
  by_cases hcolν : (YoungDiagram.ofPartition ν).colLen 0 ≤ n + 2
  · by_cases hhor : IsHorizStripOver (YoungDiagram.ofPartition μc) (YoungDiagram.ofPartition ν)
    · obtain ⟨z, hz⟩ := exists_tensorAction_eq_centralProj_mul_commU_mul_centralProj ν hcolν Q hQU
      set Fν := Pγ * centralIdempotent ν
      set Yν := blockLeftAlg ha y_anti * symIdemTail ha * centralIdempotent ν
      set X := avgS (Fν * z * Fν)
      have hFν_idem : Fν * Fν = Fν := symmetrized_block_mul ν e_anti e_anti he_idem
      have hFν_comm : ∀ σ : Perm (Fin s),
          MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) * Fν =
            Fν * MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) := fun σ => by
        simp only [Fν]
        rw [← mul_assoc, hPγ_comm σ, mul_assoc, centralIdempotent_mul_comm ν, ← mul_assoc]
      have hX_tensor : tensorAction (d := n + 2) X = tensorAction (d := n + 2) Fν * Q *
        tensorAction (d := n + 2) Fν := tensor_action_block_average ν Fν z Q (by simp only [Fν,
        mul_assoc, centralIdempotent_mul_self]) hz hQblk hFν_comm
      have hY_idem : Yν * Yν = Yν := symmetrized_block_mul ν y_anti y_anti hy_idem
      have htrY : LinearMap.trace ℂ (spechtSpace ν) (spechtAct ν Yν) = 1 :=
        trace_dual_young_block γ hγcol μc hμc_eq ν hhor hcy_mul
      have hX_comm : ∀ σ : Perm (Fin s), MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ)
        1) (1 : ℂ) * X = X * MonoidAlgebra.single (blockPerm ha (blkPerm (n := n) σ) 1) (1 : ℂ) :=
        dualBlockAverage_commutes (n := n) (s := s) (Fν * z * Fν)
      have hFX : Fν * X = X := by
        simp only [X, avgS, dualBlockAverage, mul_smul_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← hFν_comm σ, mul_assoc (MonoidAlgebra.single _ 1),
          ← mul_assoc Fν, ← mul_assoc Fν, hFν_idem, ← mul_assoc]
      have hXF : X * Fν = X := by
        simp only [X, avgS, dualBlockAverage, smul_mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
        calc MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1 * (Fν * z * Fν) *
                MonoidAlgebra.single (blockPerm ha (blkPerm σ⁻¹) 1) 1 * Fν
            = MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1 * ((Fν * z * Fν) * Fν) *
                MonoidAlgebra.single (blockPerm ha (blkPerm σ⁻¹) 1) 1 := by
              rw [mul_assoc _ _ Fν, hFν_comm σ⁻¹]; simp only [mul_assoc]
          _ = MonoidAlgebra.single (blockPerm ha (blkPerm σ) 1) 1 * (Fν * z * Fν) *
                MonoidAlgebra.single (blockPerm ha (blkPerm σ⁻¹) 1) 1 := by
              rw [mul_assoc (Fν * z), hFν_idem]
      have hY_fac : Yν = blockLeftAlg ha (blkAlg (n := n) (youngIdempotent γ)) * Fν := by
        have h1 : blkAlg (n := n) (youngIdempotent γ) * e_anti = y_anti := by
          have hcy' : youngIdempotent γ * centralIdempotent γ = youngIdempotent γ := by
            rw [centralIdempotent_mul_comm, hcy_mul]
          simp only [e_anti, y_anti, mul_smul_comm]
          congr 1
          calc blkAlg (youngIdempotent γ) * (centralIdempotent μc *
            (blkAlg (centralIdempotent γ) * antiS))
              = (blkAlg (youngIdempotent γ) * centralIdempotent μc) *
                (blkAlg (centralIdempotent γ) * antiS) := by
                simp only [mul_assoc]
            _ = centralIdempotent μc * ((blkAlg (youngIdempotent γ) *
              blkAlg (centralIdempotent γ)) * antiS) := by
                rw [centralIdempotent_mul_comm μc]; simp only [mul_assoc]
            _ = centralIdempotent μc * (blkAlg (youngIdempotent γ) * antiS) := by
                rw [← map_mul, hcy']
        simp only [Yν, Fν, Pγ]
        rw [← mul_assoc, ← mul_assoc, ← map_mul, h1]
      have hXY_comm : Yν * X = X * Yν := by
        have hX_comm_y : blockLeftAlg ha (blkAlg (n := n) (youngIdempotent γ)) * X =
            X * blockLeftAlg ha (blkAlg (n := n) (youngIdempotent γ)) := by
          have hlin : ∀ u : MonoidAlgebra ℂ (Perm (Fin s)),
              blockLeftAlg ha (blkAlg (n := n) u) * X = X * blockLeftAlg ha (blkAlg (n :=
                n) u) := by
            intro u
            induction u using MonoidAlgebra.induction_linear with
            | zero => simp
            | add u₁ u₂ h₁ h₂ =>
              rw [map_add, map_add,
                add_mul (blockLeftAlg ha (blkAlg u₁)) (blockLeftAlg ha (blkAlg u₂)) X,
                mul_add X (blockLeftAlg ha (blkAlg u₁)) (blockLeftAlg ha (blkAlg u₂)), h₁, h₂]
            | single σ r =>
              have hs : MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : ℂ) := by
                rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
              rw [hs, map_smul, map_smul, ← hblk_single σ, smul_mul_assoc, hX_comm σ,
                ← mul_smul_comm]
          exact hlin (youngIdempotent γ)
        have hFY' : Yν = Fν * blockLeftAlg ha (blkAlg (n := n) (youngIdempotent γ)) := by
          have h1 : e_anti * blkAlg (n := n) (youngIdempotent γ) = y_anti := by
            simp only [e_anti, y_anti, mul_smul_comm, smul_mul_assoc]
            congr 1
            calc centralIdempotent μc * (blkAlg (centralIdempotent γ) * antiS) *
              blkAlg (youngIdempotent γ)
                = centralIdempotent μc * (blkAlg (centralIdempotent γ) * (antiS *
                  blkAlg (youngIdempotent γ))) := by
                  simp only [mul_assoc]
              _ = centralIdempotent μc * ((blkAlg (centralIdempotent γ) *
                blkAlg (youngIdempotent γ)) * antiS) := by
                  rw [← blkAlg_mul_antiS_comm]; simp only [mul_assoc]
              _ = centralIdempotent μc * (blkAlg (youngIdempotent γ) * antiS) := by
                  rw [← map_mul, hcy_mul]
          simp only [Yν, Fν, Pγ]
          calc blockLeftAlg ha y_anti * symIdemTail ha * centralIdempotent ν
              = (blockLeftAlg ha e_anti * blockLeftAlg ha (blkAlg (youngIdempotent γ))) *
                  symIdemTail ha * centralIdempotent ν := by rw [← map_mul, h1]
            _ = blockLeftAlg ha e_anti * symIdemTail ha *
                  (blockLeftAlg ha (blkAlg (youngIdempotent γ)) * centralIdempotent ν) := by
                rw [mul_assoc (blockLeftAlg ha e_anti), ← symIdemTail_mul_comm_blockLeftAlg];
                  simp only [mul_assoc]
            _ = blockLeftAlg ha e_anti * symIdemTail ha * centralIdempotent ν *
                  blockLeftAlg ha (blkAlg (youngIdempotent γ)) := by
                rw [centralIdempotent_mul_comm ν]; simp only [mul_assoc]
        calc Yν * X = blockLeftAlg ha (blkAlg (youngIdempotent γ)) * (Fν * X) := by rw [hY_fac,
          mul_assoc]
          _ = X * blockLeftAlg ha (blkAlg (youngIdempotent γ)) := by rw [hFX, hX_comm_y]
          _ = (X * Fν) * blockLeftAlg ha (blkAlg (youngIdempotent γ)) := by rw [hXF]
          _ = X * Yν := by rw [mul_assoc, ← hFY']
      have hFY_eq : Fν * Yν = Yν := symmetrized_block_mul ν e_anti y_anti he_y
      obtain ⟨cν, hXY_eq⟩ := scalar_on_young_block ν X Yν Fν hY_idem htrY hXY_comm hFY_eq
      have hF_fac : blockLeftAlg ha (blkAlg (n := n) (centralIdempotent γ)) * Fν = Fν := by
        have h1 : blkAlg (n := n) (centralIdempotent γ) * e_anti = e_anti := by
          simp only [e_anti, mul_smul_comm]
          congr 1
          calc blkAlg (centralIdempotent γ) * (centralIdempotent μc *
            (blkAlg (centralIdempotent γ) * antiS))
              = (blkAlg (centralIdempotent γ) * centralIdempotent μc) *
                (blkAlg (centralIdempotent γ) * antiS) := by
                simp only [mul_assoc]
            _ = centralIdempotent μc * ((blkAlg (centralIdempotent γ) *
              blkAlg (centralIdempotent γ)) * antiS) := by
                rw [centralIdempotent_mul_comm μc]; simp only [mul_assoc]
            _ = centralIdempotent μc * (blkAlg (centralIdempotent γ) * antiS) := by
                rw [← map_mul, centralIdempotent_mul_self]
        simp only [Fν, Pγ]
        rw [← mul_assoc, ← mul_assoc, ← map_mul, h1]
      have havgY : avgS Yν = (spechtChar γ 1)⁻¹ • Fν :=
        average_dual_young_block γ Fν Yν hblk_single hFν_comm hY_fac hF_fac
      have hXcF_ν : spechtAct ν (X - cν • Fν) = 0 :=
        dual_average_eq_on_specht_space γ ν Fν Yν X cν hFν_idem hXF hXY_eq havgY hFν_comm hX_comm
      have hXcF_all : X - cν • Fν = 0 := scalar_eq_from_specht_block ν X Fν cν hFX
        (by simp only [Fν, mul_assoc, centralIdempotent_mul_self]) hXcF_ν
      refine ⟨cν, ?_⟩
      rw [← hX_tensor, sub_eq_zero.1 hXcF_all, map_smul]
    · refine ⟨0, ?_⟩
      have hzero := nonhorizontal_block_vanishes μc ν hhor
      have hF0 : Pγ * centralIdempotent ν = 0 := by
        have he_fac : e_anti = (c⁻¹ • (blkAlg (n := n) (centralIdempotent γ) * antiS (s :=
          s) (n := n))) *
            centralIdempotent μc := by
          simp only [e_anti, mul_smul_comm, centralIdempotent_mul_comm μc]
        simp only [Pγ]
        calc blockLeftAlg ha e_anti * symIdemTail ha * centralIdempotent ν
            = blockLeftAlg ha (c⁻¹ • (blkAlg (centralIdempotent γ) * antiS)) *
                (blockLeftAlg ha (centralIdempotent μc) * (symIdemTail ha *
                  centralIdempotent ν)) := by
              rw [he_fac, map_mul]; simp only [mul_assoc]
          _ = blockLeftAlg ha (c⁻¹ • (blkAlg (centralIdempotent γ) * antiS)) *
                (blockLeftAlg ha (centralIdempotent μc) * centralIdempotent ν *
                  symIdemTail ha) := by
              rw [centralIdempotent_mul_comm ν (symIdemTail ha)]; simp only [mul_assoc]
          _ = 0 := by rw [hzero, mul_zero]
      rw [hF0, map_zero, Matrix.zero_mul, Matrix.zero_mul, zero_smul]
  · refine ⟨0, ?_⟩
    rw [map_mul, ← centralProj, centralProj_eq_zero_of_lt_colLen ν (not_le.1 hcolν),
      Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, zero_smul]

/-- Helper: `e_anti` fixes `dualTN a` when `centralProj γ *ᵥ a = a`. -/
private theorem dual_eAnti_fix {n s : ℕ} (γ : Nat.Partition s)
    (μc : Nat.Partition (s * (n + 1)))
    (hμc_eq : YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2))
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha' : centralProj (d := n + 2) γ *ᵥ a = a) :
    let c : ℂ := ((n + 1).factorial : ℂ) ^ s
    let e_anti := centralIdempotent μc * (c⁻¹ • (blkAlg (n := n) (centralIdempotent γ) *
      antiS (s := s) (n := n)))
    tensorAction (d := n + 2) e_anti *ᵥ dualTN a = dualTN a := by
  intro c e_anti
  have hc_ne : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have h1 : tensorAction (d := n + 2) (blkAlg (n := n) (centralIdempotent γ) * antiS (s :=
    s) (n := n)) =
      PsiM * centralProj (d := n + 2) γ * PsiMᴴ := by
    rw [map_mul, ← PsiM_mul_conjTranspose, ← Matrix.mul_assoc, tensorAction_blkAlg_mul_PsiM]; rfl
  have hdual : dualTN a = PsiM *ᵥ star a := by
    funext F
    simp only [dualTN, dualT, PsiM, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hPsi_gram : (PsiM (s := s) (n := n))ᴴ * PsiM (s := s) (n := n) = c • (1 : Matrix _ _ ℂ) := by
    have h := PsiM_conjTranspose_mul_diag_mul (s := s) (n := n) (fun _ => (1 : ℂ))
    have hx1 : xcomp (fun _ : Fin (n + 2) => (1 : ℂ)) = fun _ => (1 : ℂ) := by
      funext i; simp [xcomp]
    rw [tensorMat_diagonal_one, Matrix.mul_one, hx1, tensorMat_diagonal_one] at h
    exact h
  have h2 : tensorAction (d := n + 2) (c⁻¹ • (blkAlg (n := n) (centralIdempotent γ) * antiS (s :=
    s) (n := n))) *ᵥ
      dualTN a = dualTN a := by
    rw [map_smul, h1, Matrix.smul_mulVec, hdual]
    calc c⁻¹ • ((PsiM * centralProj (d := n + 2) γ * PsiMᴴ) *ᵥ (PsiM *ᵥ star a))
        = c⁻¹ • ((PsiM * centralProj (d := n + 2) γ * (PsiMᴴ * PsiM)) *ᵥ star a) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (PsiM * centralProj (d := n + 2) γ)]
      _ = (c⁻¹ * c) • ((PsiM * centralProj (d := n + 2) γ) *ᵥ star a) := by
          rw [hPsi_gram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, smul_smul]
      _ = PsiM *ᵥ star a := by
          rw [inv_mul_cancel₀ hc_ne, one_smul, ← Matrix.mulVec_mulVec, ← star_centralProj_mulVec,
            ha']
  have hμc_fix : centralProj (d := n + 2) μc *ᵥ dualTN a = dualTN a := by
    have hsum1 : ∑ μ : Nat.Partition (s * (n + 1)), centralProj (d := n + 2) μ *ᵥ dualTN a =
      dualTN a := by
      rw [← Matrix.sum_mulVec, sum_centralProj_eq_one, Matrix.one_mulVec]
    conv_rhs => rw [← hsum1]
    symm
    rw [Finset.sum_eq_single μc]
    · intro μ _ hμne
      rw [← ha']
      exact centralProj_mulVec_dualTN γ μ (fun h => hμne (ofPartition_injective
        (h.trans hμc_eq.symm))) a
    · simp
  rw [show e_anti = centralIdempotent μc * (c⁻¹ • (blkAlg (n := n) (centralIdempotent γ) *
    antiS)) from rfl,
    map_mul, ← Matrix.mulVec_mulVec, h2, ← centralProj, hμc_fix]

/-- Helper: `Pγ` fixes `prodT (dualTN a) w` when `centralProj γ *ᵥ a = a` and `IsSymT w`. -/
private theorem dual_Pγ_fix {n s : ℕ} (γ : Nat.Partition s)
    (μc : Nat.Partition (s * (n + 1)))
    (hμc_eq : YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2))
    (a : (Fin s → Fin (n + 2)) → ℂ) (ha' : centralProj (d := n + 2) γ *ᵥ a = a)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (hw : IsSymT w) :
    let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
    let c : ℂ := ((n + 1).factorial : ℂ) ^ s
    let e_anti := centralIdempotent μc * (c⁻¹ • (blkAlg (n := n) (centralIdempotent γ) *
      antiS (s := s) (n := n)))
    let Pγ := blockLeftAlg ha e_anti * symIdemTail ha
    tensorAction (d := n + 2) Pγ *ᵥ prodT (dualTN a) w = prodT (dualTN a) w := by
  intro ha c e_anti Pγ
  set X := prodT (dualTN a) w
  have he_fix : tensorAction (d := n + 2) e_anti *ᵥ dualTN a = dualTN a :=
    dual_eAnti_fix γ μc hμc_eq a ha'
  have hsym_fix : tensorAction (d := n + 2) (symIdemTail ha) *ᵥ X = X := by
    simp only [symIdemTail, map_smul, map_sum, tensorAction_single, one_smul, Matrix.smul_mulVec,
      Matrix.sum_mulVec]
    have hterm : ∀ τ : Perm (Fin (s * (n + 1) + (n + 2) - s * (n + 1))),
        permTensorMat (d := n + 2) (blockPerm ha 1 τ) *ᵥ X = X := by
      intro τ
      funext f
      simp only [Matrix.mulVec, dotProduct, permTensorMat_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, X, prodT]
      congr 1
      · congr 1; funext i
        have hi : Fin.castAdd (n + 2) i = blockEquiv ha (Sum.inl i) := by ext; simp [blockEquiv]
        simp only [Function.comp_apply]
        conv_lhs => rw [hi, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        simp [← hi]
      · let τ' : Perm (Fin (n + 2)) := (finCongr (Nat.add_sub_cancel_left (s * (n + 1)) (n +
          2))).permCongr τ
        have hcomp : (f ∘ ⇑(blockPerm ha 1 τ)) ∘ Fin.natAdd (s * (n + 1)) =
            (f ∘ Fin.natAdd (s * (n + 1))) ∘ ⇑τ' := by
          funext j
          have hj : Fin.natAdd (s * (n + 1)) j =
              blockEquiv ha (Sum.inr ((finCongr (Nat.add_sub_cancel_left _ _)).symm j)) := by
            ext; simp [blockEquiv]
          simp only [Function.comp_apply]
          conv_lhs => rw [hj, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
          exact congrArg f (Fin.ext (by
            simp only [blockEquiv, τ', Equiv.permCongr_apply, Equiv.trans_apply,
              Perm.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply,
              Fin.val_cast, Fin.val_natAdd]))
        rw [hcomp, hw τ']
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]
  have hblk_fix : tensorAction (d := n + 2) (blockLeftAlg ha e_anti) *ᵥ X = X := by
    have hlin : ∀ u : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1)))),
        tensorAction (d := n + 2) (blockLeftAlg ha u) *ᵥ X = prodT (tensorAction (d := n +
          2) u *ᵥ dualTN a) w := by
      intro u
      induction u using MonoidAlgebra.induction_linear with
      | zero => funext f; simp [prodT]
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, Matrix.add_mulVec, Matrix.add_mulVec, h₁, h₂]
        funext f; simp [prodT]; ring
      | single σ r =>
        rw [blockLeftAlg_single, tensorAction_single, tensorAction_single, Matrix.smul_mulVec,
          Matrix.smul_mulVec]
        funext f
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, permTensorMat_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, X, prodT]
        rw [mul_assoc]; congr 1; congr 1
        · congr 1; funext i
          have hi : Fin.castAdd (n + 2) i = blockEquiv ha (Sum.inl i) := by ext; simp [blockEquiv]
          simp only [Function.comp_apply]
          conv_lhs => rw [hi, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
          simp [blockEquiv]
        · congr 1; funext j
          have hj : Fin.natAdd (s * (n + 1)) j =
              blockEquiv ha (Sum.inr ((finCongr (Nat.add_sub_cancel_left _ _)).symm j)) := by
            ext; simp [blockEquiv]
          simp only [Function.comp_apply]
          conv_lhs => rw [hj, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
          exact congrArg f (Fin.ext (by simp [blockEquiv]))
    rw [hlin e_anti, he_fix]
  simp only [Pγ, map_mul, ← Matrix.mulVec_mulVec, hsym_fix, hblk_fix]

/-- Helper: `tensorAction Pγ` is Hermitian. -/
private theorem dual_Pγ_star {n s : ℕ} (γ : Nat.Partition s)
    (μc : Nat.Partition (s * (n + 1))) :
    let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
    let c : ℂ := ((n + 1).factorial : ℂ) ^ s
    let e_anti := centralIdempotent μc * (c⁻¹ • (blkAlg (n := n) (centralIdempotent γ) *
      antiS (s := s) (n := n)))
    let Pγ := blockLeftAlg ha e_anti * symIdemTail ha
    (tensorAction (d := n + 2) Pγ)ᴴ = tensorAction (d := n + 2) Pγ := by
  intro ha c e_anti Pγ
  rw [tensorAction_starAlg]
  congr 1
  have hblk_star : starAlg (blkAlg (n := n) (centralIdempotent γ)) =
      blkAlg (n := n) (centralIdempotent γ) := by
    have hlin : ∀ u : MonoidAlgebra ℂ (Perm (Fin s)),
        starAlg (blkAlg (n := n) u) = blkAlg (n := n) (starAlg u) := by
      intro u
      induction u using MonoidAlgebra.induction_linear with
      | zero => simp [starAlg]
      | add u₁ u₂ h₁ h₂ => rw [map_add, starAlg_add, starAlg_add, map_add, h₁, h₂]
      | single σ r =>
        have hs : MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : ℂ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        have h1 : blkAlg (n := n) (MonoidAlgebra.single σ r) =
            r • MonoidAlgebra.single (blkPerm (n := n) σ) (1 : ℂ) := by
          rw [hs, map_smul]; simp [blkAlg, blkHom]
        have h2 : starAlg (MonoidAlgebra.single σ r) = star r •
          MonoidAlgebra.single σ⁻¹ (1 : ℂ) := by
          rw [hs, starAlg_smul, starAlg_single, star_one]
        have h3 : blkAlg (n := n) (MonoidAlgebra.single σ⁻¹ (1 : ℂ)) =
            MonoidAlgebra.single (blkPerm (n := n) σ)⁻¹ (1 : ℂ) := by
          have : blkPerm (n := n) σ⁻¹ = (blkPerm (n := n) σ)⁻¹ := by
            change blkHom σ⁻¹ = (blkHom σ)⁻¹; exact map_inv blkHom σ
          simp [blkAlg, blkHom, this]
        rw [h1, starAlg_smul, starAlg_single, star_one, h2, map_smul, h3]
    rw [hlin, starAlg_centralIdempotent]
  have hc_star : star c⁻¹ = c⁻¹ := by simp [c]
  have he_star : starAlg e_anti = e_anti := by
    simp only [e_anti, starAlg_mul, starAlg_smul, starAlg_centralIdempotent, starAlg_antiS,
      hblk_star, hc_star, mul_smul_comm]
    rw [← blkAlg_mul_antiS_comm, ← centralIdempotent_mul_comm μc]
  simp only [Pγ, starAlg_mul, starAlg_symIdemTail, starAlg_blockLeftAlg, he_star,
    symIdemTail_mul_comm_blockLeftAlg]

/-- **Multiplicity-one diagonalization on `prodT (dualTN a) w`**:
any matrix `Q` on `(ℂ^{n+2})^{⊗ (s(n+1) + (n+2))}` commuting with `U^{⊗ (s(n+1) + (n+2))}` for all
unitary `U ∈ U(n+2)` and with the left block permutations `blkPerm σ` (`σ ∈ S_s`) evaluates on
`prodT (dualTN a) w` (for `γ`-isotypic `a` and symmetric `w`) as a fixed linear combination of
`eigenW (dualTN a) w μ ν` depending only on `ν` (and `(γ, Q)`). -/
theorem dual_multiplicity_one_diag {n s : ℕ} (γ : Nat.Partition s)
    (hγcol : (YoungDiagram.ofPartition γ).colLen 0 ≤ n + 2)
    (Q : Matrix (Fin (s * (n + 1) + (n + 2)) → Fin (n + 2))
                (Fin (s * (n + 1) + (n + 2)) → Fin (n + 2)) ℂ)
    (hQU : ∀ U : Matrix.unitaryGroup (Fin (n + 2)) ℂ,
      tensorMat (fun _ : Fin (s * (n + 1) + (n + 2)) => (U : Matrix (Fin (n + 2)) (Fin (n +
        2)) ℂ)) * Q =
        Q * tensorMat (fun _ : Fin (s * (n + 1) + (n + 2)) => (U : Matrix (Fin (n + 2)) (Fin (n +
          2)) ℂ)))
    (hQblk : ∀ σ : Perm (Fin s),
      permTensorMat (d := n + 2) (blockPerm (Nat.le_add_right (s * (n + 1)) (n +
        2)) (blkPerm (n := n) σ) 1) * Q =
        Q * permTensorMat (d := n + 2) (blockPerm (Nat.le_add_right (s * (n + 1)) (n +
          2)) (blkPerm (n := n) σ) 1)) :
    ∃ cQ : Nat.Partition (s * (n + 1) + (n + 2)) → ℂ,
      ∀ (a : (Fin s → Fin (n + 2)) → ℂ), centralProj (d := n + 2) γ *ᵥ a = a →
      ∀ (w : (Fin (n + 2) → Fin (n + 2)) → ℂ), IsSymT w →
        star (prodT (dualTN a) w) ⬝ᵥ (Q *ᵥ prodT (dualTN a) w) =
          ∑ μ : Nat.Partition (s * (n + 1)), ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
            cQ ν * eigenW (dualTN a) w μ ν := by
  classical
  let ha := Nat.le_add_right (s * (n + 1)) (n + 2)
  set c : ℂ := ((n + 1).factorial : ℂ) ^ s
  have hμc_card : (compDiag (YoungDiagram.ofPartition γ) s (n + 2)).card = s * (n + 1) :=
    card_compDiag (YoungDiagram.ofPartition γ) hγcol (YoungDiagram.card_ofPartition γ)
  set μc : Nat.Partition (s * (n + 1)) := (compDiag (YoungDiagram.ofPartition γ) s (n +
    2)).toPartition hμc_card
  have hμc_eq : YoungDiagram.ofPartition μc = compDiag (YoungDiagram.ofPartition γ) s (n + 2) :=
    YoungDiagram.ofPartition_toPartition hμc_card
  set e_anti : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1)))) :=
    centralIdempotent μc * (c⁻¹ • (blkAlg (n := n) (centralIdempotent γ) * antiS (s := s) (n := n)))
  set Pγ : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1) + (n + 2)))) :=
    blockLeftAlg ha e_anti * symIdemTail ha
  have hdiag_ν := dual_multiplicity_one_block γ hγcol μc hμc_eq Q hQU hQblk
  choose cQ hcQ using hdiag_ν
  have hPγ_star : (tensorAction (d := n + 2) Pγ)ᴴ = tensorAction (d := n + 2) Pγ :=
    dual_Pγ_star γ μc
  refine ⟨cQ, fun a ha' w hw => ?_⟩
  set X := prodT (dualTN a) w
  have hPγ_fix : tensorAction (d := n + 2) Pγ *ᵥ X = X :=
    dual_Pγ_fix γ μc hμc_eq a ha' w hw
  have hsumX : ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        centralProj (d := n + 2) ν *ᵥ X = X := by
    rw [← Matrix.sum_mulVec, sum_centralProj_eq_one, Matrix.one_mulVec]
  have hquad : star X ⬝ᵥ (Q *ᵥ X) =
      ∑ ν : Nat.Partition (s * (n + 1) + (n + 2)),
        cQ ν * (star X ⬝ᵥ (centralProj (d := n + 2) ν *ᵥ X)) := by
    conv_lhs => rw [← hsumX]
    simp only [Matrix.mulVec_sum, star_sum, sum_dotProduct, dotProduct_sum]
    refine Finset.sum_congr rfl fun ν₁ _ => ?_
    rw [Finset.sum_eq_single ν₁]
    · have hF_eq : tensorAction (d := n + 2) (Pγ * centralIdempotent ν₁) *ᵥ X =
          centralProj (d := n + 2) ν₁ *ᵥ X := by
        rw [map_mul, ← centralProj, ← Matrix.mulVec_mulVec]
        have hcomm : centralProj (d := n + 2) ν₁ * tensorAction (d := n + 2) Pγ =
            tensorAction (d := n + 2) Pγ * centralProj (d := n + 2) ν₁ := by
          rw [centralProj, ← map_mul, ← map_mul, centralIdempotent_mul_comm]
        rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hPγ_fix]
      have hF_star : (tensorAction (d := n + 2) (Pγ * centralIdempotent ν₁))ᴴ =
          tensorAction (d := n + 2) (Pγ * centralIdempotent ν₁) := by
        rw [map_mul, ← centralProj, Matrix.conjTranspose_mul, centralProj_isHermitian, hPγ_star,
          centralProj, ← map_mul, ← map_mul, centralIdempotent_mul_comm]
      calc star (centralProj ν₁ *ᵥ X) ⬝ᵥ (Q *ᵥ (centralProj ν₁ *ᵥ X))
          = star (tensorAction (Pγ * centralIdempotent ν₁) *ᵥ X) ⬝ᵥ
              (Q *ᵥ (tensorAction (Pγ * centralIdempotent ν₁) *ᵥ X)) := by rw [hF_eq]
        _ = star X ⬝ᵥ ((tensorAction (Pγ * centralIdempotent ν₁) * Q *
              tensorAction (Pγ * centralIdempotent ν₁)) *ᵥ X) := by
            rw [Matrix.star_mulVec, hF_star, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = cQ ν₁ * (star X ⬝ᵥ (centralProj ν₁ *ᵥ X)) := by
            rw [hcQ ν₁, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hF_eq]
    · intro ν₂ _ hne
      rw [Matrix.star_mulVec, centralProj_isHermitian, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      by_cases h1 : (YoungDiagram.ofPartition ν₁).colLen 0 ≤ n + 2
      · by_cases h2 : (YoungDiagram.ofPartition ν₂).colLen 0 ≤ n + 2
        · rw [centralProj_mul_commU_mul_centralProj_eq_zero ν₂ ν₁ hne h2 h1 Q hQU,
            Matrix.zero_mulVec, dotProduct_zero]
        · rw [centralProj_eq_zero_of_lt_colLen ν₂ (not_le.1 h2), Matrix.zero_mul, Matrix.zero_mul,
            Matrix.zero_mulVec, dotProduct_zero]
      · rw [centralProj_eq_zero_of_lt_colLen ν₁ (not_le.1 h1), Matrix.mul_zero,
          Matrix.zero_mulVec, dotProduct_zero]
    · simp
  rw [hquad, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hμc_only : ∑ μ : Nat.Partition (s * (n + 1)), eigenW (dualTN a) w μ ν =
      eigenW (dualTN a) w μc ν := by
    rw [Finset.sum_eq_single μc]
    · intro μ _ hμne
      refine eigenW_eq_zero_of_proj (dualTN a) w ν ?_
      rw [← ha']
      exact centralProj_mulVec_dualTN γ μ (fun h => hμne (ofPartition_injective
        (h.trans hμc_eq.symm))) a
    · simp
  have hμc_fix : centralProj (d := n + 2) μc *ᵥ dualTN a = dualTN a := by
    have hsum1 : ∑ μ : Nat.Partition (s * (n + 1)), centralProj (d := n + 2) μ *ᵥ dualTN a =
      dualTN a := by
      rw [← Matrix.sum_mulVec, sum_centralProj_eq_one, Matrix.one_mulVec]
    conv_rhs => rw [← hsum1]
    symm
    rw [Finset.sum_eq_single μc]
    · intro μ _ hμne
      rw [← ha']
      exact centralProj_mulVec_dualTN γ μ (fun h => hμne (ofPartition_injective
        (h.trans hμc_eq.symm))) a
    · simp
  have hblk_μc : tensorAction (d := n + 2) (blockLeftAlg ha (centralIdempotent μc)) *ᵥ X = X := by
    have hlin : ∀ u : MonoidAlgebra ℂ (Perm (Fin (s * (n + 1)))),
        tensorAction (d := n + 2) (blockLeftAlg ha u) *ᵥ X = prodT (tensorAction (d := n +
          2) u *ᵥ dualTN a) w := by
      intro u
      induction u using MonoidAlgebra.induction_linear with
      | zero => funext f; simp [prodT]
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, Matrix.add_mulVec, Matrix.add_mulVec, h₁, h₂]
        funext f; simp [prodT]; ring
      | single σ r =>
        rw [blockLeftAlg_single, tensorAction_single, tensorAction_single, Matrix.smul_mulVec,
          Matrix.smul_mulVec]
        funext f
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, permTensorMat_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, X, prodT]
        rw [mul_assoc]; congr 1; congr 1
        · congr 1; funext i
          have hi : Fin.castAdd (n + 2) i = blockEquiv ha (Sum.inl i) := by ext; simp [blockEquiv]
          simp only [Function.comp_apply]
          conv_lhs => rw [hi, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
          simp [blockEquiv]
        · congr 1; funext j
          have hj : Fin.natAdd (s * (n + 1)) j =
              blockEquiv ha (Sum.inr ((finCongr (Nat.add_sub_cancel_left _ _)).symm j)) := by
            ext; simp [blockEquiv]
          simp only [Function.comp_apply]
          conv_lhs => rw [hj, blockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
          exact congrArg f (Fin.ext (by simp [blockEquiv]))
    rw [hlin (centralIdempotent μc), ← centralProj, hμc_fix]
  rw [hμc_only, eigenW, map_mul, ← centralProj, ← Matrix.mulVec_mulVec]
  have hcomm : centralProj (d := n + 2) ν * tensorAction (d := n +
    2) (blockLeftAlg ha (centralIdempotent μc)) =
      tensorAction (d := n + 2) (blockLeftAlg ha (centralIdempotent μc)) * centralProj (d := n +
        2) ν := by
    rw [centralProj, ← map_mul, ← map_mul, centralIdempotent_mul_comm]
  rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hblk_μc]

end DualSchurAndMultiplicityOne

/-! ## Section 3C (Part 2): Partial-Transpose Quadratic Form, Pullback Matrices, and Coherent
Formula (1) -/

end Lieb.Durfee
