/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Exit

/-! # Plateau in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral Filter
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

open Classical in
/-- The condition that a walk of the indicated budget reaches the element from the starting region.
-/
def reaches (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : G) (n : ℕ) : Prop :=
  let V := shifts L A K
  ∃ a ∈ L.power A 20, ∃ z, L.Walk A V (price L V N) L.e z n ∧ L.mul z a x

open Classical in
/-- The least capped cost at which a shift walk reaches an element. -/
def level (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : G) := least N.factorial (reaches L A K N x)

open Classical in
/-- The normalized distance cutoff at the finite factorial scale. -/
def hill (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (N : ℕ) (x : G) : ℝ := 1 - (level L A K N x : ℝ) / N.factorial

open Classical in
/-- The limiting upper value of the cutoff along the factorial scales. -/
def plateauWeight (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (x : G) := limsup (fun n : ℕ => hill L A K (n + 1) x) atTop

open Classical in
/-- Evaluate the asymptotic cutoff at a point of the ambient window. -/
def broad (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (x : Window L A) := plateauWeight L A K x.val

open Classical in
theorem hill_mem (N : ℕ) (x : G) : hill L A K N x ∈ Set.Icc (0 : ℝ) 1 := by
  have b : level L A K N x ≤ N.factorial := least_le (.inl rfl)
  have p := Nat.factorial_pos N
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr b)),
    sub_le_self _ (by positivity)⟩

open Classical in
theorem plateau_mem (x : G) : plateauWeight L A K x ∈ Set.Icc (0 : ℝ) 1 := by
  have z := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n + 1) x).1
  have o := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n + 1) x).2
  exact ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le o)
    (fun b hb => (z.and hb).exists.elim fun _ e => e.1.trans e.2),
    limsup_le_of_le (isBoundedUnder_of_eventually_ge z).isCoboundedUnder_le o⟩

variable (h : L.Covered K A)
include h

open Classical in
theorem broad_one (x : Window L A) (hx : x.val ∈ L.power A 20) : broad L A K x = 1 := by
  have z (N : ℕ) : level L A K N x.val = 0 := Nat.eq_zero_of_le_zero
    (least_le (.inr ⟨x.val, hx, L.e,.nil (identity_mem h 24 (by decide) (by decide)), L.left _⟩))
  simp [broad, plateauWeight, hill, z, limsup_const]

variable (hK : 1 ≤ K.base)
include hK

open Classical in
theorem cheap_level {x : G} {N : ℕ} (pos : 0 < N) (lt : level L A K N x < N.factorial) :
    ∃ a ∈ L.power A 20, ∃ z ∈ L.power A 4,
      L.Walk A (shifts L A K) (price L (shifts L A K) N) L.e z (level L A K N x) ∧
      L.mul z a x := by
  have eq : radius L A (shifts L A K) (price L (shifts L A K) N) N.factorial =
      N.factorial := by
    have e := radius_eq hK h N pos
    dsimp only at e
    convert e using 1
    congr 3 <;> apply Subsingleton.elim
  obtain ⟨a, ha, z, p, m⟩ := (least_spec _ (reaches L A K N x)).resolve_left lt.ne
  exact ⟨a, ha, z, safe p (cap := N.factorial) (by rw [eq]; exact lt), p, m⟩

open Classical in
theorem broad_support : Supported 24 (broad L A K) := by
  intro i nz
  by_contra bad
  have z (n : ℕ) : hill L A K (n + 1) i.val = 0 := by
    have e : level L A K (n + 1) i.val = (n + 1).factorial := by
      apply le_antisymm (least_le (.inl rfl))
      by_contra! lt
      obtain ⟨_, ha, _, hz, _, m⟩ := cheap_level h hK (Nat.succ_pos n) lt
      exact bad (joined h hz ha (by decide) m)
    have p := Nat.factorial_pos (n + 1)
    rw [hill, e, div_self (by positivity), sub_self]
  apply nz
  unfold broad plateauWeight
  simp only [z, limsup_const]

open Classical in
theorem hill_edge {x y : G} (hg : g ∈ shifts L A K) (m : L.mul g x y)
    {j N : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) (le : j ≤ N) :
    hill L A K N x - hill L A K N y ≤ (j : ℝ)⁻¹ := by
  let V := shifts L A K
  let w := price L V N
  have hd : level L A K N y ≤ level L A K N x + w g := by
    by_cases lt : level L A K N x < N.factorial
    · obtain ⟨a, ha, z, hz, p, q⟩ := cheap_level h hK (pos.trans_le le) lt
      obtain ⟨b, hb, r⟩ := join h hg.1 hz (by decide)
      obtain ⟨c, _, s⟩ := join h hb ha (by decide)
      exact least_le (.inr ⟨a, ha, b, p.step hg r (pad h hb (by decide) (by decide)), L.assoc r q
          s m ▸ s⟩)
    exact le_trans (show level L A K N y ≤ N.factorial from least_le (.inl rfl)) (by omega)
  have pj : w g * j ≤ N.factorial := (Nat.mul_le_mul_left _
    ((longest_spec L V N g).2.2 _ le run)).trans_eq (price_spec L (pos.trans_le le) g hg).2.1
  have p := Nat.factorial_pos N
  have d : (level L A K N y : ℝ) ≤ level L A K N x + (w g : ℝ) := by exact_mod_cast hd
  have r : (w g : ℝ) * j ≤ N.factorial := by exact_mod_cast pj
  have u := div_le_div_of_nonneg_right d (Nat.cast_nonneg N.factorial)
  rw [add_div] at u
  have b : (w g : ℝ) / N.factorial ≤ (j : ℝ)⁻¹ := by field_simp; exact r
  unfold hill
  linarith only [u, b]

open Classical in
theorem plateau_edge {x y : G} (hg : g ∈ shifts L A K) (m : L.mul g x y)
    {j : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) :
    plateauWeight L A K x - plateauWeight L A K y ≤ (j : ℝ)⁻¹ := by
  have z := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n + 1) x).1
  have o := Eventually.of_forall (f := atTop) fun n => (hill_mem (L := L) (A := A)
    (K := K) (n + 1) y).2
  rw [sub_le_comm]
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le o)
  intro b hb
  rw [sub_le_iff_le_add]
  apply limsup_le_of_le (isBoundedUnder_of_eventually_ge z).isCoboundedUnder_le
  apply (hb.and (eventually_ge_atTop j)).mono
  intro n hn
  exact (sub_le_iff_le_add.mp (hill_edge h hK hg m pos run (N := n + 1) (by omega))).trans
    (by linarith [hn.1])

open Classical in
theorem broad_lipschitz (hg : g ∈ shifts L A K) (ext : Extends g σ)
    {j : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) (x : Window L A) :
    |delta σ (broad L A K) x| ≤ (j : ℝ)⁻¹ := by
  have s := broad_support h hK
  by_cases a : (σ.symm x).val ∈ L.power A 60
  · have m := ext _ a
    rw [Equiv.apply_symm_apply] at m
    have r := cancel_shift h (pad h hg.1 (by decide) (by decide)) x.property m
    exact abs_sub_le_iff.mpr ⟨plateau_edge h hK (shifts_inv h hg) r pos (run_inv h run),
      plateau_edge h hK hg m pos run⟩
  have q : broad L A K (σ.symm x) = 0 :=
    Classical.byContradiction fun nz => a (pad h (s _ nz) (by decide) (by decide))
  have p : broad L A K x = 0 := by
    by_contra nz
    exact a (back_active h (pad h hg.1 (by decide) (by decide)) ext
      (x := σ.symm x) (by rw [Equiv.apply_symm_apply]; exact pad h (s _ nz) (by decide) (by
          decide)))
  simp only [delta, p, q, sub_zero, abs_zero]
  positivity

end BGT.Local.Paths
