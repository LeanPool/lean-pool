/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Detection
public import LeanPool.EffectiveBGT.Stages

/-! # Probe in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

open Classical in
/-- A squared-displacement inequality for the one-step kernel on supported vectors. -/
def Probe (σ : Equiv.Perm (Window L A)) (c : ℝ) :=
  ∀ x, Supported 24 x → normSq (delta σ (L.kernel A *ᵥ x)) ≤ c ^ 2 * normSq x

open Classical in
/-- Restrict a vector to the sixteenth local power by setting other entries to zero. -/
def restrict16 (x : Window L A → ℝ) (i : Window L A) : ℝ :=
  if i.val ∈ L.power A 16 then x i else 0

open Classical in
theorem restrict_norm (x : Window L A → ℝ) : normSq (restrict16 x) ≤ normSq x := by
  apply sum_le_sum
  intro i _
  simp only [restrict16]
  split <;> simp [sq_nonneg]

open Classical in
omit [Fintype (Window L A)] in
theorem restrict_support (x : Window L A → ℝ) : Supported 16 (restrict16 x) := by
  intro i hi
  by_contra b
  simp [restrict16, b] at hi

variable (h : L.Covered K A)
include h

open Classical in
theorem plateau_apply (hg : g ∈ L.power A 4) (ext : Extends g σ)
    (u : Window L A → ℝ) (flat : ∀ i : Window L A, i.val ∈ L.power A 20 → u i = 1)
    (x : Window L A → ℝ) :
    difference L A g *ᵥ x = -restrict16 (delta σ (weighted u *ᵥ restrict16 x)) := by
  funext i
  simp only [Pi.neg_apply, delta, restrict16]
  by_cases hi : i.val ∈ L.power A 16
  · have inv := back_active h (pad h hg (by decide) (by decide)) ext (x := σ.symm i)
      (by rw [Equiv.apply_symm_apply]; exact pad h hi (by decide) (by decide))
    have q := ext (σ.symm i) inv
    rw [Equiv.apply_symm_apply] at q
    have r := cancel_shift h (pad h hg (by decide) (by decide)) i.property q
    have hi' := joined h (inverse_power h hg (by decide)) hi (by decide) r
    rw [ite_eq_left hi, neg_sub]
    simp only [mulVec, dotProduct, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : j.val ∈ L.power A 16
    · have e := edge_shift h (pad h hg (by decide) (by decide)) ext (σ.symm i) j
        (by rw [Equiv.apply_symm_apply]; exact pad h hi (by decide) (by decide))
        (pad h hj (by decide) (by decide))
      rw [Equiv.apply_symm_apply] at e
      simp only [weighted, of_apply, flat _ hi', flat i (pad h hi (by decide) (by decide)),
        flat j (pad h hj (by decide) (by decide)), one_mul, mul_one, difference,
        ite_eq_left (And.intro hi hj), shifted_entry h ext i j hj, restrict16, ite_eq_left hj,
            kernel, e, sub_mul]
    simp [difference, restrict16, hj]
  simp [mulVec, dotProduct, difference, hi]

open Classical in
theorem plateau (hg : g ∈ L.power A 4) (ext : Extends g σ)
    (u : Window L A → ℝ) (flat : ∀ i : Window L A, i.val ∈ L.power A 20 → u i = 1)
    (op : ∀ x, Supported 16 x →
      normSq (delta σ (weighted u *ᵥ x)) ≤ ((272 * (unitCost K : ℝ))⁻¹) ^ 2 * normSq x) :
    g ∈ shifts L A K := by
  refine ⟨hg,?_⟩
  intro x
  rw [plateau_apply h hg ext u flat]
  simp only [normSq, Pi.neg_apply, neg_sq]
  exact (restrict_norm _).trans ((op _ (restrict_support x)).trans
    (mul_le_mul_of_nonneg_left (restrict_norm x) (sq_nonneg _)))

open Classical in
omit h in
/-- A squared-displacement inequality for the thirty-second power of the kernel. -/
def PowerProbe (σ : Equiv.Perm (Window L A)) (c : ℝ) :=
  ∀ x, Supported 24 x → normSq (delta σ (L.kernel A ^ 32 *ᵥ x)) ≤ c ^ 2 * normSq x

open Classical in
theorem probe_mul {v w : G} (hg : g ∈ L.power A 4)
    {τ π : Equiv.Perm (Window L A)} (ev : Extends v σ) (eg : Extends g τ)
    (ew : Extends w π) (m : L.mul v g w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : PowerProbe σ a) (q : PowerProbe τ b) : PowerProbe π (a + b) := by
  intro x sx
  have eq : delta π (L.kernel A ^ 32 *ᵥ x) = delta (σ * τ) (L.kernel A ^ 32 *ᵥ x) := by
    apply delta_congr
    intro i nz
    have hi := pad h (power_supported h (m := 32) (by decide) sx i nz) (n := 56) (by decide) (by
        decide)
    have hi' := pad h hi (n := 60) (by decide) (by decide)
    have t := eg i hi'
    exact Subtype.ext (L.assoc m t (ew i hi') (ev (τ i) (pad h (joined h hg hi (by decide) t) (by
        decide) (by decide))))
  rw [eq]
  exact delta_mul _ _ _ ha hb (normSq_nonneg _) (p _ sx) (q _ sx)

open Classical in
omit [Fintype (Window L A)] h in
theorem kernel_unweighted : weighted (L := L) (A := A) (fun _ => 1) = L.kernel A := by
  ext
  simp [weighted]

open Classical in
/-- Local interpolation only needs commutation on the original input. -/
theorem probe_half (ext : Extends g σ) {m : ℕ} (hm : 24 + (m + m) ≤ 60)
    {x : Window L A → ℝ} (sx : Supported 24 x) {b : ℝ}
    (bd : normSq (delta σ (L.kernel A ^ (m + m) *ᵥ x)) ≤
      (2 * b ^ (m + m)) ^ 2 * normSq x) :
    normSq (delta σ (L.kernel A ^ m *ᵥ x)) ≤ (2 * b ^ m) ^ 2 * normSq x := by
  let J := L.kernel A
  let z := delta σ x
  have comm (j : ℕ) (hj : 24 + j ≤ 60) : delta σ (J ^ j *ᵥ x) = J ^ j *ᵥ z := by
    unfold z J
    rw [← delta_apply, ← delta_apply, sub_mulVec, one_mulVec, sub_mulVec, one_mulVec,
        mulVec_sub, power_commute h ext hj sx]
  rw [comm _ hm] at bd
  rw [comm _ (by omega)]
  have tr : Jᵀ = J := by
    have e := (hermitian h (fun _ => 1)).eq
    simpa [kernel_unweighted, J, Matrix.conjTranspose_eq_transpose_of_trivial] using e
  have eq : normSq (J ^ m *ᵥ z) = z ⬝ᵥ (J ^ (m + m) *ᵥ z) := by
    rw [show normSq (J ^ m *ᵥ z) = (J ^ m *ᵥ z) ⬝ᵥ (J ^ m *ᵥ z) by simp [dotProduct, normSq, sq],
      dotProduct_mulVec, ← mulVec_transpose, transpose_pow, tr, mulVec_mulVec, pow_add,
          dotProduct_comm]
  apply le_of_sq_le_sq _ (mul_nonneg (sq_nonneg _) (normSq_nonneg _))
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  refine (mul_le_mul (norm_delta σ x) bd (normSq_nonneg _)
    (mul_nonneg (by norm_num) (normSq_nonneg _))).trans_eq ?_
  rw [pow_add]
  ring

open Classical in
theorem interpolate (ext : Extends g σ) {c : ℝ} (hc : 0 ≤ c)
    (cost : c ≤ ((16 * (cutoffD K : ℝ))⁻¹) ^ 32) (p : PowerProbe σ c) :
    Probe σ (8 * (cutoffD K : ℝ))⁻¹ := by
  intro x sx
  let b := (16 * (cutoffD K : ℝ))⁻¹
  have h32 : normSq (delta σ (L.kernel A ^ (16 + 16) *ᵥ x)) ≤
      (2 * b ^ (16 + 16)) ^ 2 * normSq x := by
    apply (p x sx).trans
    apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
    exact pow_le_pow_left₀ hc (cost.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) _
  have h16 := probe_half h ext (m := 16) (by decide) sx h32
  have h8 := probe_half h ext (m := 8) (by decide) sx h16
  have h4 := probe_half h ext (m := 4) (by decide) sx h8
  have h2 := probe_half h ext (m := 2) (by decide) sx h4
  have h1 := probe_half h ext (m := 1) (by decide) sx h2
  rw [pow_one, pow_one] at h1
  apply h1.trans
  apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
  have hp := cutoffD_pos K
  apply pow_le_pow_left₀ (by unfold b; positivity)
  unfold b
  field_simp
  norm_num

open Classical in
theorem probe_detect (hK : 1 ≤ K.base) (ext : Extends g σ) {c : ℝ}
    (small : (param K : ℝ) * c ^ 2 < 1) (probe : Probe σ c) : g ∈ L.power A 4 := by
  let u := fun _ : Window L A => (1 : ℝ)
  let a := L.indicator A
  let f := weighted u *ᵥ a
  by_contra bad
  have disjoint : ∀ x, f x ≠ 0 → f (σ x) = 0 := by
    intro x hx
    by_contra hy
    have hx' := test_support h u hx
    exact bad (overlap h hx' (test_support h u hy) (ext x (pad h hx' (by decide) (by decide))))
  have lb : normSq f ≤ normSq (delta σ f) := by
    unfold normSq
    rw [← Equiv.sum_comp σ (fun i => (delta σ f) i ^ 2)]
    apply sum_le_sum
    intro i _
    by_cases hi : f i = 0
    · rw [hi]; simp [sq_nonneg]
    simp [delta, disjoint i hi]
  have norm : normSq a = (A.card : ℝ) := by
    rw [← test_mass h]
    exact sum_congr rfl (fun i _ => by simp [a, indicator])
  have sa : Supported 24 a := by
    intro i hi
    have hi' : i.val ∈ A := by simpa [a, indicator] using hi
    exact pad h (letter hi' h) (by decide) (by decide)
  have bd : normSq (delta σ f) ≤ c ^ 2 * A.card := by
    unfold f u
    rw [kernel_unweighted, ← norm]
    exact probe a sa
  have lo := (test_lower h u (fun _ _ => rfl) hK).trans
    (mul_le_mul_of_nonneg_left (lb.trans bd) (Nat.cast_nonneg _))
  rw [← mul_assoc] at lo
  exact (not_lt_of_ge lo) (mul_lt_of_lt_one_left (card_pos h) small)

open Classical in
omit h [Fintype (Window L A)] in
theorem test_small (K : Budget) : (param K : ℝ) * ((272 * (unitCost K : ℝ))⁻¹) ^ 2 < 1 := by
  have hp := param_big K
  have b : 1 ≤ (branch K : ℝ) := by exact_mod_cast branch_pos K
  have p : 0 < (param K : ℝ) := by linarith
  have le : (param K : ℝ) ≤ 272 * (unitCost K : ℝ) := by
    unfold unitCost
    push_cast
    have e : (param K : ℝ) ≤ (param K : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by decide)
    linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (param K : ℝ) ^ 4)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ p le) 2) p.le)
  field_simp
  linarith

open Classical in
theorem probe_shift (hK : 1 ≤ K.base) (ext : Extends g σ) {c : ℝ}
    (hc : 0 ≤ c) (small : c ≤ (272 * (unitCost K : ℝ))⁻¹) (probe : Probe σ c) : g ∈ shifts L A K
        := by
  have tiny : (param K : ℝ) * c ^ 2 < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc small _) (by positivity)) (test_small K)
  apply plateau h (probe_detect h hK ext tiny probe) ext (fun _ => 1) (by intros; rfl)
  intro x sx
  rw [kernel_unweighted]
  exact (probe x (fun i z => pad h (sx i z) (by decide) (by decide))).trans
      (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hc small _) (normSq_nonneg x))
end BGT.Local.Paths
