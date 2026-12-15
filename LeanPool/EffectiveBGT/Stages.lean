/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Cells
public import LeanPool.EffectiveBGT.Displacement

/-! Approximate 32 right steps on inputs supported in the 26th power.
Stage i takes two steps on the (28 + 2i)-th power. The spectral threshold
increases by a factor b at each stage, offsetting the increase in mass. -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]

open Classical in
theorem projection_contract {J : Matrix ι ι ℝ} (h : J.IsHermitian) (t : ℝ) :
    OpSq (projection h t) (1 ^ 2) := by
  apply op_back
  intro i
  split <;> simp

open Classical in
theorem projection_commutes {J : Matrix ι ι ℝ} (h : J.IsHermitian) (t : ℝ) :
    J * (1 - projection h t) = (1 - projection h t) * J := by
  apply (Function.LeftInverse.injective (back_change h.eigenvectorUnitary))
  simp only [projection, change_mul, change_sub, change_back, diag_change h,
    cut, mul_sub, sub_mul, mul_one, one_mul, diagonal_mul_diagonal, mul_comm]

open Classical in
theorem power_residual {J : Matrix ι ι ℝ} (h : J.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) : OpSq ((1 - projection h t) * J ^ (n + 1)) ((t ^ (n + 1)) ^ 2) := by
  let P := projection h t
  have comm := projection_commutes h t
  induction n with
  | zero => simpa using projection_residual h ht
  | succ n ih =>
    have e : (1 - P) * J * ((1 - P) * J ^ (n + 1)) = (1 - P) * J ^ (n + 1 + 1) := by
      have idem : (1 - P) * (1 - P) = 1 - P := by
        rw [mul_sub, mul_one, sub_mul, one_mul, show P * P=P from (projection_laws h t).1,
          sub_self, sub_zero]
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (1 - P) J, comm, ← Matrix.mul_assoc, idem,
        Matrix.mul_assoc, ← pow_succ']
    rw [← e, pow_succ' t (n + 1), mul_pow]
    exact (projection_residual h ht).mul ih (sq_nonneg _)

open Classical in
theorem complement_contract {J : Matrix ι ι ℝ} (h : J.IsHermitian) (t : ℝ) :
    OpSq (1 - projection h t) (1 ^ 2) := by
  have e : 1 - projection h t = back h.eigenvectorUnitary
      (diagonal (fun i => (1 : ℝ) - if t < |h.eigenvalues i| then 1 else 0)) := by
    apply Function.LeftInverse.injective (back_change h.eigenvectorUnitary)
    rw [change_sub, change_one, projection, change_back, change_back, cut, ← diagonal_one,
      diagonal_sub]
  rw [e]
  apply op_back
  intro i
  split <;> simp

open Classical in
omit [DecidableEq ι] in
theorem mass_left {J : Matrix ι ι ℝ} (b : OpSq J 1) (M : Matrix ι ι ℝ) :
    mass (J * M) ≤ mass M := by
  unfold mass
  rw [sum_comm, sum_comm (f := fun i j => M i j ^ 2)]
  apply sum_le_sum
  intro j _
  have hb := b (fun i => M i j)
  rw [one_mul] at hb
  exact hb

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)
include h

open Classical in
theorem kernel_commute_wide (ext : Extends g σ)
    (x : Window L A → ℝ) (supp : Supported 59 x) :
    shift σ *ᵥ L.kernel A *ᵥ x = L.kernel A *ᵥ shift σ *ᵥ x := by
  funext i
  rw [shift_apply]
  change ∑ j, L.kernel A (σ.symm i) j * x j = ∑ j, L.kernel A i j * (shift σ *ᵥ x) j
  rw [← Equiv.sum_comp σ (fun j => L.kernel A i j * (shift σ *ᵥ x) j)]
  apply sum_congr rfl
  intro j _
  rw [shift_apply, Equiv.symm_apply_apply]
  by_cases z : x j = 0
  · simp [z]
  have hj := supp j z
  have sj := ext j (pad h hj (by decide) (by decide))
  have same : L.Edge A (σ.symm i) j ↔ L.Edge A i (σ j) := by
    constructor
    · intro e
      obtain ⟨a, ha, q⟩ := reverse_edge h (x := σ.symm i) (y := j) e
      have u := ext _ (pad h (joined h hj (letter ha h) (by decide) q) (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at u
      obtain ⟨v, _, r⟩ := join h (σ j).property (letter ha h) (by decide)
      exact reverse_edge h (x := σ j) (y := i) ⟨a, ha, L.assoc sj q r u ▸ r⟩
    · intro e
      obtain ⟨a, ha, q⟩ := reverse_edge h (x := i) (y := σ j) e
      obtain ⟨v, hv, r⟩ := join h hj (letter ha h) (by decide)
      let y : Window L A := ⟨v, pad h hv (by decide) (by decide)⟩
      have u := ext y (pad h hv (by decide) (by decide))
      have eq : σ.symm i = y := (Equiv.symm_apply_eq _).mpr (Subtype.ext (L.assoc sj r q u))
      rw [eq]
      exact reverse_edge h (x := j) (y := y) ⟨a, ha, r⟩
  simp only [kernel, of_apply, same]

open Classical in
theorem kernel_supported {n : ℕ} (hn : n + 1 ≤ 200)
    {b : Window L A → ℝ} (sb : Supported n b) : Supported (n + 1) (L.kernel A *ᵥ b) := by
  intro i nz
  by_contra bad
  apply nz
  unfold mulVec dotProduct
  apply sum_eq_zero
  intro j _
  by_cases z : b j = 0
  · simp [z]
  have no : ¬ L.Edge A i j := by
    intro e
    obtain ⟨a, ha, q⟩ := reverse_edge h (x := i) (y := j) e
    exact bad (joined h (sb j z) (letter ha h) hn q)
  simp [kernel, no]

open Classical in
theorem power_supported {n m : ℕ} (hm : n + m ≤ 200)
    {x : Window L A → ℝ} (sx : Supported n x) : Supported (n + m) (L.kernel A ^ m *ᵥ x) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ← Nat.add_assoc]
    exact kernel_supported h (by omega) (ih (by omega))

open Classical in
theorem power_commute (ext : Extends g σ) {n m : ℕ} (hm : n + m ≤ 60)
    {x : Window L A → ℝ} (sx : Supported n x) :
    shift σ *ᵥ L.kernel A ^ m *ᵥ x = L.kernel A ^ m *ᵥ shift σ *ᵥ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec,
      ← ih (by omega)]
    exact kernel_commute_wide h ext _ fun i nz =>
      pad h (power_supported h (m := m) (by omega) sx i nz) (by omega) (by decide)

open Classical in
omit h in
/-- The characteristic function of a specified local power inside the ambient window. -/
def mask (L : Local G) (A : Finset G) (a : ℕ) (x : Window L A) : ℝ :=
  if x.val ∈ L.power A a then 1 else 0

open Classical in
theorem masked_power {n m a : ℕ} (ha : a ≤ 200) (hm : n + m ≤ a)
    {x : Window L A → ℝ} (sx : Supported n x) :
    weighted (mask L A a) ^ m *ᵥ x = L.kernel A ^ m *ᵥ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ' (L.kernel A), ← mulVec_mulVec, ← mulVec_mulVec, ih (by omega)]
    let y := L.kernel A ^ m *ᵥ x
    have sy := power_supported h (m := m) (by omega) sx
    have e : (fun i => mask L A a i * y i) = y := by
      funext i
      by_cases z : y i = 0
      · simp [z]
      simp [mask, pad h (sy i z) (n := a) (by omega) ha]
    funext i
    change (weighted (mask L A a) *ᵥ y) i = (L.kernel A *ᵥ y) i
    rw [weighted_apply, e]
    by_cases z : (L.kernel A *ᵥ y) i = 0
    · simp [z]
    simp [mask, pad h (kernel_supported h (by omega) sy i z) (n := a) (by omega) ha]

open Classical in
omit h [Fintype (Window L A)] in
theorem mask_mem (a : ℕ) (i : Window L A) : mask L A a i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mask
  split <;> simp

open Classical in
omit h in
/-- The ordered products of squared weighted kernels at the successive masking scales. -/
def stages (L : Local G) (A : Finset G) [Fintype (Window L A)] :
    ℕ → Matrix (Window L A) (Window L A) ℝ
  | 0 => 1
  | i + 1 => weighted (mask L A (27 + 2 * i + 1)) ^ 2 * stages L A i

open Classical in
theorem stages_exact {n : ℕ} (le : n ≤ 16) {x : Window L A → ℝ} (sx : Supported 26 x) :
    stages L A n *ᵥ x = L.kernel A ^ (2 * n) *ᵥ x := by
  induction n with
  | zero => simp [stages]
  | succ n ih =>
    rw [stages, ← mulVec_mulVec, ih (by omega),
      masked_power h (by omega) (by omega) (power_supported h (m := 2 * n) (by omega) sx),
      mulVec_mulVec, ← pow_add, show 2 + 2 * n = 2 * (n + 1) by omega]

open Classical in
/-- The uniform mass bound used for all stages of the kernel construction. -/
def stageMass (K : Budget) := param K ^ 6 * branch K ^ 51

open Classical in
omit h [Fintype (Window L A)] in
theorem stageMass_pos (K : Budget) : 0 < stageMass K :=
  Nat.mul_pos (pow_pos (param_pos K) _) (pow_pos (branch_pos K) _)

open Classical in
theorem stages_mass (hK : 1 ≤ K.base) (n : ℕ) :
    mass (stages L A (n + 1)) ≤ ((stageMass K : ℕ) : ℝ) := by
  induction n with
  | zero =>
    rw [stages, stages, Matrix.mul_one, sq]
    apply (mass_left (weighted_contract h (mask_mem _)) _).trans
    have le : multiplier (param K) (branch K) (27 + 2 * 0) ≤ stageMass K :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (branch_pos K) (by decide : 21 ≤ 51))
    apply le_trans _ (Nat.cast_le.mpr le)
    apply patch_energy h hK (by decide) _ (mask_mem _)
    intro i nz
    exact of_not_not fun e => nz (by simp [mask, e])
  | succ n ih =>
    rw [stages, sq, Matrix.mul_assoc]
    exact (mass_left (weighted_contract h (mask_mem _)) _).trans
      ((mass_left (weighted_contract h (mask_mem _)) _).trans ih)

open Classical in
/-- Product of the first n squared reciprocal thresholds, for n ≤ 16. -/
def stagePrecision (k d n : ℕ) := k ^ (n * (31 - n)) * d ^ (2 * n)

open Classical in
omit h [Fintype (Window L A)] in
theorem stagePrecision_step (k d i : ℕ) (le : i < 16) :
    stagePrecision k d (i + 1) = (k ^ (15 - i) * d) ^ 2 * stagePrecision k d i := by
  have e : (i + 1) * (31 - (i + 1)) = (15 - i) * 2 + i * (31 - i) := by
    have e₁ : i + (31 - i) = 31 := by omega
    have e₂ : i + (31 - (i + 1)) = 30 := by omega
    nlinarith [congrArg (fun z : ℕ => i * z) e₁, congrArg (fun z : ℕ => i * z) e₂,
      show i + (15 - i) = 15 by omega]
  rw [stagePrecision, stagePrecision, e, pow_add, show 2 * (i + 1) = 2 + 2 * i by omega, pow_add,
    pow_mul, mul_pow]
  ring

open Classical in
/-- At each pair of right steps, only the previously unapproximated
part needs a new low-rank correction. The errors therefore multiply. -/
theorem stages_rank (hK : 1 ≤ K.base) {d : ℕ} (pd : 0 < d) {n : ℕ} (le : n ≤ 16) :
    ∃ N : Matrix (Window L A) (Window L A) ℝ, N.rank ≤ n * stageMass K * d ^ 2 ∧
      OpSq (stages L A n - N) (((stagePrecision (branch K) d n : ℝ)⁻¹) ^ 2) := by
  induction n with
  | zero =>
    refine ⟨0, by simp,?_⟩
    intro x
    simp [stages, stagePrecision]
  | succ i ih =>
    obtain ⟨N, r, a⟩ := ih (by omega)
    let k := branch K
    let D := k ^ (15 - i) * d
    let u := mask L A (27 + 2 * i + 1)
    let J := weighted u
    have g := hermitian h u
    let P := projection g (D : ℝ)⁻¹
    let B := stages L A i
    have pk : 0 < k := branch_pos K
    have dp : 0 < D := by unfold D; positivity
    have m : mass J ≤ (multiplier (param K) k (27 + 2 * i) : ℝ) := by
      apply patch_energy h hK (by omega) _ (mask_mem _)
      intro x nz
      exact of_not_not fun e => nz (by simp [mask, e])
    have b : P.rank ≤ stageMass K * d ^ 2 := by
      apply ((projection_rank g D).trans (retained_card g m dp)).trans
      unfold D
      have me : multiplier (param K) k (27 + 2 * i) = param K ^ 6 * k ^ (21 + 2 * i) := by
        unfold multiplier
        split_ifs <;> first | omega | rw [show 27 + 2 * i - 6=21 + 2 * i by omega]
      rw [me, mul_pow, ← pow_mul, ← mul_assoc, mul_assoc (param K ^ 6), ← pow_add,
        show 21 + 2 * i + (15 - i) * 2=51 by omega]
      exact le_rfl
    refine ⟨J ^ 2 * N + P * J ^ 2 * (B - N),?_,?_⟩
    · apply (rank_sum _ _).trans
      apply (Nat.add_le_add ((rank_mul_le_right _ _).trans r)
        ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans b))).trans
      rw [Nat.succ_mul, add_mul]
    have e : stages L A (i + 1) - (J ^ 2 * N + P * J ^ 2 * (B - N)) = (1 - P) * J ^ 2 * (B - N) :=
        by
      change J ^ 2 * B - _ = _
      rw [sub_mul, one_mul, sub_mul, Matrix.mul_sub (J ^ 2), sub_add_eq_sub_sub]
    rw [e, stagePrecision_step _ _ _ le, Nat.cast_mul, Nat.cast_pow, mul_inv, ← inv_pow, mul_pow]
    exact (power_residual g (by positivity : 0 ≤ (D : ℝ)⁻¹) 1).mul a (sq_nonneg _)

end BGT.Local.Paths
