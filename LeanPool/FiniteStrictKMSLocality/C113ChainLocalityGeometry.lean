/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113NearestNeighborGeometry
public import LeanPool.FiniteStrictKMSLocality.C113ThermalRestriction

/-! Physical right/left extension chains with static premises derived from
literal finite-spin support. Retain R-1 extensions on each side, exactly.
-/

@[expose] public section

noncomputable section
open Matrix Set Finset
open scoped BigOperators Kronecker Matrix.Norms.L2Operator
namespace C113.ChainGeometry
variable {N : ℕ}
variable {L : Fin N → Type*} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i, Nonempty (L i)]
/-- Classical decidability of membership in a chain site subset. -/
local instance decidableMemChainSiteSet (S : Set (Fin N)) : DecidablePred (· ∈ S) :=
  Classical.decPred _
/-- A chain site subset inherits finiteness from the chain. -/
local instance fintypeChainSiteSet (S : Set (Fin N)) : Fintype S := Fintype.ofFinite S
/-- Classical decidable equality for restricted chain configurations. -/
local instance decidableEqCoordsChainSiteSet (S : Set (Fin N)) : DecidableEq (Coords L S) :=
  Classical.decEq _

lemma LocalData.onsite_commute_restrictedH_left (D : LocalData L) (l u i : ℕ) (hil : i < l) :
    Commute (D.onsite i) (D.restrictedH l u) := by
  apply (D.onsite_support i).commute L (D.restrictedH_support l u)
  apply Set.disjoint_left.mpr
  intro j hj hi
  change j.val = i at hj
  change l ≤ j.val ∧ j.val < u at hi
  omega

lemma LocalData.bond_commute_restrictedH_left (D : LocalData L) (l u i : ℕ) (hil : i + 1 < l) :
    Commute (D.bond i) (D.restrictedH l u) := by
  apply (D.bond_support i).commute L (D.restrictedH_support l u)
  apply Set.disjoint_left.mpr
  intro j hj hi
  change j.val = i ∨ j.val = i + 1 at hj
  change l ≤ j.val ∧ j.val < u at hi
  omega

lemma LocalData.onsite_commute_supported_left (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u i : ℕ} (hQ : Supports L (interval l u) Q) (hil : i < l) : Commute (D.onsite i) Q := by
  apply (D.onsite_support i).commute L hQ
  apply Set.disjoint_left.mpr
  intro j hj hi
  change j.val = i at hj
  change l ≤ j.val ∧ j.val < u at hi
  omega

lemma LocalData.bond_commute_supported_left (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u i : ℕ} (hQ : Supports L (interval l u) Q) (hil : i + 1 < l) : Commute (D.bond i) Q := by
  apply (D.bond_support i).commute L hQ
  apply Set.disjoint_left.mpr
  intro j hj hi
  change j.val = i ∨ j.val = i + 1 at hj
  change l ≤ j.val ∧ j.val < u at hi
  omega

/-- Left extension stops at the finite chain boundary, with zero later terms. -/
def LocalData.leftOnsite (D : LocalData L) (l r : ℕ) : Matrix (Config L) (Config L) ℂ :=
  if r < l then D.onsite (l-(r+1)) else 0

/-- The left bond at each extension step, padded by zero past the boundary. -/
def LocalData.leftBond (D : LocalData L) (l r : ℕ) : Matrix (Config L) (Config L) ℂ :=
  if r < l then D.bond (l-(r+1)) else 0

omit [∀ i, Nonempty (L i)] in
lemma LocalData.leftOnsite_hermitian (D : LocalData L) (l r : ℕ) :
    (D.leftOnsite l r).IsHermitian := by
  dsimp [LocalData.leftOnsite]
  split_ifs
  · exact D.onsite_hermitian _
  · simp [Matrix.IsHermitian]

omit [∀ i, Nonempty (L i)] in
lemma LocalData.leftBond_hermitian (D : LocalData L) (l r : ℕ) : (D.leftBond l r).IsHermitian := by
  dsimp [LocalData.leftBond]
  split_ifs
  · exact D.bond_hermitian _
  · simp [Matrix.IsHermitian]

omit [∀ i, Nonempty (L i)] in
lemma LocalData.leftBond_norm (D : LocalData L) {J : ℝ} (hJ : 0 ≤ J)
    (hbound : ∀ i, ‖D.bond i‖ ≤ J) (l r : ℕ) : ‖D.leftBond l r‖ ≤ J := by
  dsimp [LocalData.leftBond]
  split_ifs
  · exact hbound _
  · simpa using hJ

omit [∀ i, Nonempty (L i)] in
/-- The actual left locality recursion equals the clipped finite restriction. -/
lemma LocalData.hamiltonian_left (D : LocalData L) {l u : ℕ} (hlu : l < u) (r : ℕ) :
    C113.FactorialLocality.hamiltonian (D.restrictedH l u)
      (D.leftOnsite l) (D.leftBond l) r = D.restrictedH (l-r) u := by
  induction r with
  | zero => simp [C113.FactorialLocality.hamiltonian]
  | succ r ih =>
      rw [C113.FactorialLocality.hamiltonian, ih]
      by_cases hr : r < l
      · have hstep := D.restrictedH_left (l := l-(r+1)) (u := u) (by omega)
        have hnext : l-(r+1)+1 = l-r := by omega
        rw [hnext] at hstep
        simpa only [LocalData.leftOnsite, LocalData.leftBond, ite_eq_left hr,
          Nat.succ_eq_add_one] using hstep.symm
      · have hcurr : l-r = 0 := by omega
        have hnext : l-(r+1) = 0 := by omega
        simp only [LocalData.leftOnsite, LocalData.leftBond, ite_eq_right hr,
          hcurr, hnext, add_zero]

/-- The first bond is unrestricted; only the next bond uses disjointness. -/
theorem LocalData.left_static (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u u₀ : ℕ} (hlu : l < u) (hQ : Supports L (interval l u₀) Q) :
    (∀ r, Commute (D.leftOnsite l r)
      (C113.FactorialLocality.hamiltonian (D.restrictedH l u)
        (D.leftOnsite l) (D.leftBond l) r)) ∧
    (∀ r, Commute (D.leftOnsite l r) Q) ∧
    (∀ r, Commute (D.leftBond l (r+1))
      (C113.FactorialLocality.hamiltonian (D.restrictedH l u)
        (D.leftOnsite l) (D.leftBond l) r)) ∧
    (∀ r, Commute (D.leftBond l (r+1)) Q) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r
    rw [D.hamiltonian_left hlu]
    dsimp [LocalData.leftOnsite]
    split_ifs with hr
    · exact D.onsite_commute_restrictedH_left (l-r) u (l-(r+1)) (by omega)
    · exact Commute.zero_left _
  · intro r
    dsimp [LocalData.leftOnsite]
    split_ifs with hr
    · exact D.onsite_commute_supported_left hQ (by omega)
    · exact Commute.zero_left _
  · intro r
    rw [D.hamiltonian_left hlu]
    dsimp [LocalData.leftBond]
    split_ifs with hr
    · exact D.bond_commute_restrictedH_left (l-r) u (l-(r+1+1)) (by omega)
    · exact Commute.zero_left _
  · intro r
    dsimp [LocalData.leftBond]
    split_ifs with hr
    · exact D.bond_commute_supported_left hQ (by omega)
    · exact Commute.zero_left _

/-- DRE11's real-time restriction bound for actual finite spin tensors, with
arbitrary onsite magnitudes and the source R-1 retained-extension convention. -/
theorem LocalData.right_finite_tail (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u : ℕ} (hlu : l < u) (hQ : Supports L (interval l u) Q)
    {J : ℝ} (hJ : 0 ≤ J) (hbound : ∀ i, ‖D.bond i‖ ≤ J)
    {R M : ℕ} (hR : 1 ≤ R) (hRM : R - 1 ≤ M) (t : ℝ) :
    ‖C113.ThermalSpectral.tau (D.restrictedH l (u+M)) t Q -
      C113.ThermalSpectral.tau (D.restrictedH l (u+(R-1))) t Q‖ ≤
      ‖Q‖ * min 2 (∑ m ∈ Ico R (M+1), (2*J*|t|)^m / (m.factorial : ℝ)) := by
  obtain ⟨hhH,hhQ,hVH,hVQ⟩ := D.right_static hlu hQ
  have h := C113.FactorialLocality.finite_chain_tail hJ
    (D.restrictedH_hermitian l u) (fun r => D.onsite_hermitian (u+r))
    (fun r => D.bond_hermitian (u+r-1)) (fun r => hbound (u+r-1))
    hhH hhQ hVH hVQ hR hRM t
  simpa only [D.hamiltonian_right hlu] using h

lemma interval_mono {l u l' u' : ℕ} (hleft : l' ≤ l) (hright : u ≤ u') :
    interval (N := N) l u ⊆ interval l' u' := by
  intro i hi
  change l ≤ i.val ∧ i.val < u at hi
  change l' ≤ i.val ∧ i.val < u'
  omega

omit [∀ i, Nonempty (L i)] in
lemma LocalData.onsite_zero (D : LocalData L) {i : ℕ} (hi : N ≤ i) : D.onsite i = 0 := by
  simp [LocalData.onsite, Nat.not_lt.mpr hi]

omit [∀ i, Nonempty (L i)] in
lemma LocalData.bond_zero (D : LocalData L) {i : ℕ} (hi : N ≤ i + 1) : D.bond i = 0 := by
  simp [LocalData.bond, Nat.not_lt.mpr hi]

omit [∀ i, Nonempty (L i)] in
/-- Extending a restriction past the actual finite right boundary adds zeros. -/
lemma LocalData.restrictedH_clipped (D : LocalData L) {l u : ℕ} (hlN : l < N) (hNu : N ≤ u) :
    D.restrictedH l u = D.restrictedH l N := by
  have hon : (∑ i ∈ Ico N u, D.onsite i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact D.onsite_zero (Finset.mem_Ico.mp hi).1
  have hbond : (∑ i ∈ Ico (N-1) (u-1), D.bond i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact D.bond_zero (by have := (Finset.mem_Ico.mp hi).1; omega)
  have ho := sum_Ico_consecutive D.onsite (by omega : l ≤ N) hNu
  have hb := sum_Ico_consecutive D.bond (by omega : l ≤ N-1) (by omega : N-1 ≤ u-1)
  rw [hon, add_zero] at ho
  rw [hbond, add_zero] at hb
  exact congrArg₂ (· + ·) ho.symm hb.symm

/-- A concrete physical right chain, suitable for the thermal restriction theorem. -/
def LocalData.rightChain (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u : ℕ} (hlu : l < u) (hQ : Supports L (interval l u) Q)
    {J : ℝ} (hbound : ∀ i, ‖D.bond i‖ ≤ J) : C113.ThermalRestriction.Chain Q J :=
  let hs := D.right_static hlu hQ
  { initial := D.restrictedH l u
    onsite := fun r => D.onsite (u+r)
    bond := fun r => D.bond (u+r-1)
    initial_hermitian := D.restrictedH_hermitian l u
    onsite_hermitian := fun r => D.onsite_hermitian (u+r)
    bond_hermitian := fun r => D.bond_hermitian (u+r-1)
    bond_bound := fun r => hbound (u+r-1)
    onsite_commute_previous := hs.1
    onsite_commute_input := hs.2.1
    bond_commute_previous := hs.2.2.1
    bond_commute_input := hs.2.2.2 }

lemma LocalData.rightChain_H (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u : ℕ} (hlu : l < u) (hQ : Supports L (interval l u) Q)
    {J : ℝ} (hbound : ∀ i, ‖D.bond i‖ ≤ J) (r : ℕ) :
    (D.rightChain hlu hQ hbound).H r = D.restrictedH l (u+r) :=
  D.hamiltonian_right hlu r

/-- A concrete left chain padded by zero onsite/bond terms after reaching site 0. -/
def LocalData.leftChain (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u u₀ : ℕ} (hlu : l < u) (hQ : Supports L (interval l u₀) Q)
    {J : ℝ} (hJ : 0 ≤ J) (hbound : ∀ i, ‖D.bond i‖ ≤ J) : C113.ThermalRestriction.Chain Q J :=
  let hs := D.left_static hlu hQ
  { initial := D.restrictedH l u
    onsite := D.leftOnsite l
    bond := D.leftBond l
    initial_hermitian := D.restrictedH_hermitian l u
    onsite_hermitian := D.leftOnsite_hermitian l
    bond_hermitian := D.leftBond_hermitian l
    bond_bound := D.leftBond_norm hJ hbound l
    onsite_commute_previous := hs.1
    onsite_commute_input := hs.2.1
    bond_commute_previous := hs.2.2.1
    bond_commute_input := hs.2.2.2 }

lemma LocalData.leftChain_H (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u u₀ : ℕ} (hlu : l < u) (hQ : Supports L (interval l u₀) Q)
    {J : ℝ} (hJ : 0 ≤ J) (hbound : ∀ i, ‖D.bond i‖ ≤ J) (r : ℕ) :
    (D.leftChain hlu hQ hJ hbound).H r = D.restrictedH (l-r) u :=
  D.hamiltonian_left hlu r

/-- The max-padded right endpoint is the actual full Hamiltonian restriction. -/
lemma LocalData.rightChain_full (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {u R : ℕ} (hu : 0 < u) (huN : u ≤ N) (hQ : Supports L (interval 0 u) Q)
    {J : ℝ} (hbound : ∀ i, ‖D.bond i‖ ≤ J) :
    (D.rightChain hu hQ hbound).H (max (N-u) (R-1)) = D.restrictedH 0 N := by
  rw [D.rightChain_H hu hQ hbound]
  apply D.restrictedH_clipped (by omega : 0 < N)
  have hmax := le_max_left (N-u) (R-1)
  omega

/-- The max-padded left endpoint matches the retained right restriction. -/
lemma LocalData.leftChain_full (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u u₀ R : ℕ} (hlu : l < u) (hQ : Supports L (interval l u₀) Q)
    {J : ℝ} (hJ : 0 ≤ J) (hbound : ∀ i, ‖D.bond i‖ ≤ J) :
    (D.leftChain hlu hQ hJ hbound).H (max l (R-1)) = D.restrictedH 0 u := by
  rw [D.leftChain_H hlu hQ hJ hbound]
  have hmax := le_max_left l (R-1)
  have hz : l-max l (R-1) = 0 := by omega
  rw [hz]

/-- The actual retained left restriction has the exact R-1 source window. -/
lemma LocalData.leftChain_retained (D : LocalData L) {Q : Matrix (Config L) (Config L) ℂ}
    {l u u₀ R : ℕ} (hlu : l < u) (hQ : Supports L (interval l u₀) Q)
    {J : ℝ} (hJ : 0 ≤ J) (hbound : ∀ i, ‖D.bond i‖ ≤ J) :
    (D.leftChain hlu hQ hJ hbound).H (R-1) = D.restrictedH (l-(R-1)) u :=
  D.leftChain_H hlu hQ hJ hbound (R-1)


end C113.ChainGeometry
