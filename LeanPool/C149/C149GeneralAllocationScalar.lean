/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.AnchorRounding
public import LeanPool.C149.RankCountEnvelope

/-! The parameter-independent integer allocation argument of Section 6 and
Appendix C. The inputs below are local scalar geometry facts, not an allocation
equality, a matrix upper bound, or an assumed optimizer. Specialization to the
literal qubit curve is deliberately a separate mathematical join. -/

@[expose] public section

noncomputable section
namespace C149.GeneralAllocationScalar
open C149DRE43AnchorRounding C149DRE43RankCount

/-- The value of a feasible scalar rank candidate, or the product value otherwise. -/
def candidateValue (H : ℝ → ℝ) (a beta : ℝ) (N : ℕ) (xi : ℝ) (m : ℕ) : ℝ :=
  if 1 ≤ m ∧ m ≤ N ∧ 0 ≤ activeInput N m beta xi then
    rankValue H N m a beta xi else a*xi

/-- The greatest candidate value over the ranks from zero through `N`. -/
def finiteAllocation (H : ℝ → ℝ) (a beta : ℝ) (N : ℕ) (xi : ℝ) : ℝ :=
  (Finset.range (N+1)).sup' ⟨0,Finset.mem_range.mpr (by omega)⟩
    (candidateValue H a beta N xi)

/-- The finite allocation value up to the cap and its constant continuation beyond it. -/
def allocationValue (H : ℝ → ℝ) (a beta : ℝ) (N : ℕ) (xi : ℝ) : ℝ :=
  if xi ≤ beta then finiteAllocation H a beta N xi else a*beta

theorem product_le_finiteAllocation (H : ℝ → ℝ) (a beta : ℝ) (N : ℕ) (xi : ℝ) :
    a * xi ≤ finiteAllocation H a beta N xi := by
  have hh := Finset.le_sup' (candidateValue H a beta N xi)
    (show 0 ∈ Finset.range (N+1) from Finset.mem_range.mpr (by omega))
  simpa [candidateValue,finiteAllocation] using hh

theorem candidateValue_le_finiteAllocation (H : ℝ → ℝ) (a beta : ℝ)
    (N m : ℕ) (hm : m ≤ N) (xi : ℝ) :
    candidateValue H a beta N xi m ≤ finiteAllocation H a beta N xi := by
  exact Finset.le_sup' (candidateValue H a beta N xi)
    (show m ∈ Finset.range (N+1) from Finset.mem_range.mpr (by omega))

theorem rankValue_le_finiteAllocation (H : ℝ → ℝ) (a beta : ℝ)
    {N m : ℕ} (xi : ℝ) (hm : 1 ≤ m) (hmN : m ≤ N)
    (hy : 0 ≤ activeInput N m beta xi) :
    rankValue H N m a beta xi ≤ finiteAllocation H a beta N xi := by
  simpa [candidateValue,hm,hmN,hy] using
    candidateValue_le_finiteAllocation H a beta N m hmN xi

theorem finiteAllocation_le (H : ℝ → ℝ) (a beta : ℝ) (N : ℕ) (xi V : ℝ)
    (hp : a * xi ≤ V)
    (hr : ∀ m, 1 ≤ m → m ≤ N → 0 ≤ activeInput N m beta xi →
      rankValue H N m a beta xi ≤ V) :
    finiteAllocation H a beta N xi ≤ V := by
  apply Finset.sup'_le
  intro m hm
  dsimp [candidateValue]
  split_ifs with h
  · exact hr m h.1 h.2.1 h.2.2
  · exact hp

theorem H_le_finiteAllocation (H : ℝ → ℝ) (a beta : ℝ)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : 0 ≤ xi) :
    H xi ≤ finiteAllocation H a beta N xi := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : activeInput N N beta xi = xi := by
    unfold activeInput
    field_simp [hn]
    ring
  have hh := rankValue_le_finiteAllocation H a beta xi (by omega : 1 ≤ N) le_rfl
    (by rw [he]; exact hxi)
  simpa [rankValue,he,hn] using hh

theorem low_support_identity (H S : ℝ → ℝ) (a beta : ℝ)
    {N j : ℕ} (xi lambda : ℝ) (hN : 0 < N) (hj : 1 ≤ j)
    (hS : S lambda = H (activeInput N j beta xi) - lambda * activeInput N j beta xi) :
    lambda*xi+lowEnvelope N j beta (a-lambda) (S lambda) =
      rankValue H N j a beta xi := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  rw [hS]
  unfold lowEnvelope rankValue activeInput
  field_simp [hn,hj']
  ring

theorem low_anchor_identity (H S : ℝ → ℝ) (a beta ya lambda : ℝ)
    {N j : ℕ} (xi : ℝ) (hN : 0 < N)
    (hS : S lambda = H ya - lambda * ya) :
    lambda*xi+lowEnvelope N j beta (a-lambda) (S lambda) =
      anchorUpper H N j a beta ya lambda xi := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hS]
  unfold lowEnvelope anchorUpper anchorGain
  field_simp [hn]
  ring

theorem low_zero_le_product (S : ℝ → ℝ) (a beta ys : ℝ)
    {N j : ℕ} (xi : ℝ) (hN : 0 < N) (hj : 1 ≤ j) (ha : 0 ≤ a)
    (hS : S 0 = a * ys) (hy : ys ≤ activeInput N j beta xi) :
    lowEnvelope N j beta a (S 0) ≤ a*xi := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hy' := mul_le_mul_of_nonneg_left hy hj'.le
  have hid : (j:ℝ)*activeInput N j beta xi =
      beta*(j:ℝ)-(N:ℝ)*(beta-xi) := by
    unfold activeInput
    field_simp [hj'.ne']
  rw [hid] at hy'
  rw [hS]
  unfold lowEnvelope
  apply (div_le_iff₀ hn).mpr
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hy')]

/-- These facts are exactly what the scalar qubit branch must supply. In
particular neither the desired finite formula nor classical optimality occurs
as a field. The printed strict anchor inequalities supply `gap` and `slope`. -/
structure AnchorGeometry (H S : ℝ → ℝ) (a beta ya ys margin lambdaA : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  anchor_nonneg : 0 ≤ ya
  anchor_lt_beta : ya < beta
  slope : 0 ≤ lambdaA ∧ lambdaA ≤ margin
  concave : ConcaveOn ℝ (Set.Icc ya ((beta+ya)/2)) H
  tangent : ∀ y ∈ Set.Icc ya ((beta+ya)/2), H y ≤ H ya+lambdaA*(y-ya)
  gap : 0 < roundingGap H a beta ya
  anchor_support : S lambdaA = H ya-lambdaA*ya
  later_support : ∀ y, ya ≤ y → y < ys →
    ∃ lambda, 0 ≤ lambda ∧ lambda ≤ margin ∧ S lambda = H y-lambda*y
  zero_support : S 0 = a*ys

theorem low_support_family_upper (H S : ℝ → ℝ) (a alpha beta ya ys margin lambdaA : ℝ)
    (g : AnchorGeometry H S a beta ya ys margin lambdaA)
    {N j : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : ya ≤ xi) (hxib : xi < beta)
    (hj : 1 ≤ j) (hjN : j ≤ N) (Y : ℝ)
    (hsupport : ∀ lambda, 0 ≤ lambda → lambda ≤ margin →
      Y ≤ lambda * xi + rankEnvelope N j alpha beta (a - lambda) (S lambda)) :
    Y ≤ finiteAllocation H a beta N xi := by
  have hlow : ∀ lambda, 0 ≤ lambda → lambda ≤ margin →
      Y ≤ lambda*xi+lowEnvelope N j beta (a-lambda) (S lambda) := by
    intro lambda hl hm
    simpa only [rankEnvelope,ite_eq_left hjN] using hsupport lambda hl hm
  by_cases hy : ya ≤ activeInput N j beta xi
  · by_cases hys : activeInput N j beta xi < ys
    · obtain ⟨lambda,hl,hm,hS⟩ := g.later_support _ hy hys
      have hb := hlow lambda hl hm
      rw [low_support_identity H S a beta xi lambda hN hj hS] at hb
      exact hb.trans (rankValue_le_finiteAllocation H a beta xi hj hjN
        (g.anchor_nonneg.trans hy))
    · have hb := hlow 0 le_rfl (g.slope.1.trans g.slope.2)
      simp only [zero_mul,zero_add,sub_zero] at hb
      exact (hb.trans (low_zero_le_product S a beta ys xi hN hj g.a_nonneg
        g.zero_support (le_of_not_gt hys))).trans (product_le_finiteAllocation H a beta N xi)
  · have hb := hlow lambdaA g.slope.1 g.slope.2
    rw [low_anchor_identity H S a beta ya lambdaA xi hN g.anchor_support] at hb
    obtain ⟨hk2,hkN,hjk,hky,hky0,hgap,hgappos⟩ :=
      under_anchor_exclusion_of_concave H a beta ya lambdaA xi hN hj hjN
        g.anchor_nonneg g.anchor_lt_beta hxi hxib g.concave g.tangent g.gap
        (lt_of_not_ge hy)
    exact (show Y ≤ rankValue H N (roundedRank N beta ya xi) a beta xi by linarith).trans
      (rankValue_le_finiteAllocation H a beta xi (by omega) hkN hky0)

theorem positive_support_family_upper (H S : ℝ → ℝ) (a alpha beta ya ys margin lambdaA : ℝ)
    (g : AnchorGeometry H S a beta ya ys margin lambdaA)
    (hfull : ∀ lambda, 0 ≤ lambda → lambda ≤ margin → alpha * (a - lambda) ≤ S lambda)
    {N j : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : ya ≤ xi) (hxib : xi < beta)
    (hj : 1 ≤ j) (Y : ℝ)
    (hsupport : ∀ lambda, 0 ≤ lambda → lambda ≤ margin →
      Y ≤ lambda * xi + rankEnvelope N j alpha beta (a - lambda) (S lambda)) :
    Y ≤ finiteAllocation H a beta N xi := by
  by_cases hjN : j ≤ N
  · exact low_support_family_upper H S a alpha beta ya ys margin lambdaA g
      hN xi hxi hxib hj hjN Y hsupport
  · apply low_support_family_upper H S a alpha beta ya ys margin lambdaA g
      hN xi hxi hxib (by omega : 1 ≤ N) le_rfl Y
    intro lambda hl hm
    exact (hsupport lambda hl hm).trans (add_le_add le_rfl
      (rank_envelope_le_full alpha beta (a-lambda) (S lambda) hN (by omega)
        (hfull lambda hl hm)))

theorem all_support_families_upper (H S : ℝ → ℝ) (a alpha beta ya ys margin lambdaA : ℝ)
    (g : AnchorGeometry H S a beta ya ys margin lambdaA)
    (hfull : ∀ lambda, 0 ≤ lambda → lambda ≤ margin → alpha * (a - lambda) ≤ S lambda)
    {N : ℕ} (hN : 0 < N) (xi : ℝ) (hxi : ya ≤ xi) (hxib : xi < beta)
    (j : ℕ) (Y : ℝ) (hzero : j = 0 → Y ≤ a * xi)
    (hsupport : ∀ lambda, 0 ≤ lambda → lambda ≤ margin →
      Y ≤ lambda * xi + rankEnvelope N j alpha beta (a - lambda) (S lambda)) :
    Y ≤ finiteAllocation H a beta N xi := by
  by_cases hj : j=0
  · exact (hzero hj).trans (product_le_finiteAllocation H a beta N xi)
  · exact positive_support_family_upper H S a alpha beta ya ys margin lambdaA g hfull
      hN xi hxi hxib (by omega) Y hsupport

/-- Every feasible rank candidate is implemented by an actual finite list,
with m active entries and N-m saturated entries. Only the scalar endpoint
identity is required; no equal-allocation optimality is used. -/
theorem exists_rank_allocation (H : ℝ → ℝ) (a beta : ℝ) (hb : 0 ≤ beta)
    (hHbeta : H beta = a * beta) {N m : ℕ} (hN : 0 < N)
    (hm : 1 ≤ m) (hmN : m ≤ N) (xi : ℝ) (hy : 0 ≤ activeInput N m beta xi) :
    ∃ v : Fin N → ℝ, (∀ i, 0 ≤ v i) ∧
      (N:ℝ)⁻¹ * ∑ i, v i = xi ∧
      (N:ℝ)⁻¹ * ∑ i, H (v i) = rankValue H N m a beta xi := by
  classical
  let e : (Fin m ⊕ Fin (N-m)) ≃ Fin N :=
    (finSumFinEquiv (m:=m) (n:=N-m)).trans (finCongr (Nat.add_sub_of_le hmN))
  let z := activeInput N m beta xi
  let v : Fin N → ℝ := fun i => Sum.elim (fun _ => z) (fun _ => beta) (e.symm i)
  have hv (i : Fin N) : 0 ≤ v i := by
    dsimp [v]
    cases e.symm i <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · exact hy
    · exact hb
  have hsum (f : ℝ → ℝ) : ∑ i, f (v i) = (m:ℝ)*f z+((N-m:ℕ):ℝ)*f beta := by
    calc
      ∑ i, f (v i) = ∑ i : Fin m ⊕ Fin (N-m), f (v (e i)) :=
        (Equiv.sum_comp e (fun i => f (v i))).symm
      _ = _ := by simp [v,Fintype.sum_sum_type]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨v,hv,?_,?_⟩
  · rw [show (∑ i, v i) = (m:ℝ)*z+((N-m:ℕ):ℝ)*beta from hsum id,Nat.cast_sub hmN]
    dsimp [z,activeInput]
    field_simp [hn,hm0]
    ring
  · rw [hsum H,hHbeta,Nat.cast_sub hmN]
    dsimp [rankValue,z]
    field_simp [hn]
    ring

end C149.GeneralAllocationScalar
