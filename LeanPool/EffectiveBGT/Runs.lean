/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Probe
public import LeanPool.EffectiveBGT.KernelCell

/-! # Runs in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} {S : Set G}

open Classical in
theorem product_val {w : List G} {z : G} (p : L.Product w z) : L.val w = z := by
  induction w generalizing z with
  | nil => exact (p.nil L).symm
  | cons a w ih =>
    obtain ⟨b, c, hb, hc, m⟩ := p.cut L [a] w rfl
    rw [hb.single L, ← ih hc] at m
    exact L.total_eq m

variable (h : L.Covered K A)
include h

open Classical in
theorem total_mul {x y : G} {i j : ℕ} (hx : x ∈ L.power A i)
    (hy : y ∈ L.power A j) (len : i + j ≤ 200) : L.mul x y (L.total x y) := by
  obtain ⟨z, _, p⟩ := join h hx hy len
  rwa [L.total_eq p]

open Classical in
/-- A bound for the right fold on short words supplies all interval
products and all their splits, regardless of the number of letters. -/
theorem controlled_product {n : ℕ}
    (small : ∀ w : List G, w.length ≤ n → (∀ a ∈ w, a ∈ S) → L.val w ∈ L.power A 4)
    {w : List G} (len : w.length ≤ n) (mem : ∀ a ∈ w, a ∈ S) :
    L.Product w (L.val w) := by
  have split (b c : List G) (l : b.length + c.length ≤ n)
      (mb : ∀ a ∈ b, a ∈ S) (mc : ∀ a ∈ c, a ∈ S) :
      L.mul (L.val b) (L.val c) (L.val (b++c)) := by
    induction b with
    | nil => exact L.left _
    | cons x b ih =>
      rw [List.length_cons] at l
      have mx := mb x (by simp)
      have mt := fun a (ha : a ∈ b) => mb a (by simp [ha])
      have hx := small [x] (by simp; omega) (by simpa using mx)
      rw [show L.val [x] = x from L.total_eq (L.right _)] at hx
      have hb := small b (by omega) mt
      have hc := small c (by omega) mc
      have xb := total_mul h hx hb (by decide)
      have hxb := small (x::b) (by simp; omega) mb
      have hbc := small (b++c) (by rw [List.length_append]; omega)
        (fun a ha => (List.mem_append.mp ha).elim (mt a) (mc a))
      have q := total_mul h hxb hc (by decide)
      have r := total_mul h hx hbc (by decide)
      have e := L.assoc xb (ih (by omega) mt) q r
      rw [e] at q
      exact q
  refine ⟨L.val, rfl, fun x => L.total_eq (L.right _), rfl,?_⟩
  intro a b c d eq
  subst w
  simp only [List.length_append] at len
  exact split b c (by omega) (fun x hx => mem x (by simp [hx]))
    (fun x hx => mem x (by simp [hx]))

open Classical in
theorem run_of_values {g : G} {j : ℕ} (small : S ⊆ L.power A 4)
    (p : ∀ i, 1 ≤ i → i ≤ j → L.val (List.replicate i g) ∈ S) :
    Run L S g j := by
  intro i hi le
  refine ⟨_, p i hi le, controlled_product h (S := {g}) (n := j) ?_ (by simpa) ?_⟩
  · intro w len mem
    by_cases hw : w = []
    · subst w
      exact identity_mem h 4 (by decide) (by decide)
    have e : w = List.replicate w.length g := by
      apply List.ext_getElem
      · simp
      intro k hk _
      simpa using mem w[k] (List.getElem_mem hk)
    rw [e]
    exact small (p _ (List.length_pos_of_ne_nil hw) len)
  · intro a ha
    exact (List.mem_replicate.mp ha).2

variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}

open Classical in
/-- A run of shifts with witnesses controlling the displacement operators along it. -/
def Monitored (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    (g : G) (j : ℕ) :=
  Run L (shifts L A K) g j ∧
  ∀ i ≤ j, ∃ z, L.Product (List.replicate i g) z ∧ ∃ τ : Equiv.Perm (Window L A),
    Extends z τ ∧ Probe τ (8 * (cutoffD K : ℝ))⁻¹

open Classical in
/-- Each prefix is tested on the high power and then interpolated. -/
theorem probe_run (hK : 1 ≤ K.base) (hg : g ∈ L.power A 4) (ext : Extends g σ)
    {c : ℝ} (hc : 0 ≤ c) (p : PowerProbe σ c)
    {j : ℕ} (cost : (j : ℝ) * c ≤ ((16 * (cutoffD K : ℝ))⁻¹) ^ 32) : Monitored L A K g j := by
  have sm : (8 * (cutoffD K : ℝ))⁻¹ ≤ (272 * (unitCost K : ℝ))⁻¹ :=
    inv_anti₀ (by have := unit_pos K; positivity)
      (by rw [cutoffD, Nat.cast_mul]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (unitCost K)])
  have aux (i : ℕ) (le : i ≤ j) :
      have z := L.val (List.replicate i g)
      z ∈ shifts L A K ∧ ∃ τ : Equiv.Perm (Window L A), Extends z τ ∧ PowerProbe τ (i * c) := by
    induction i with
    | zero =>
      have e : Extends (L.e) (1 : Equiv.Perm (Window L A)) := fun _ _ => L.left _
      have b : PowerProbe (1 : Equiv.Perm (Window L A)) (0 * c) := by
        intro x _
        simp [normSq, delta, pull_end]
      simp only [List.replicate_zero, Nat.cast_zero]
      have bound : (0 : ℝ) * c ≤ ((16 * (cutoffD K : ℝ))⁻¹) ^ 32 := by
        rw [zero_mul]
        positivity
      exact ⟨probe_shift h hK e (by positivity) sm (interpolate h e (by positivity) bound b),
        1, e, b⟩
    | succ i ih =>
      obtain ⟨hz, τ, et, q⟩ := ih (by omega)
      have m := total_mul h hg hz.1 (by decide)
      have sy := joined h hg hz.1 (by decide) m
      obtain ⟨π, ep⟩ := extend_shift h (pad h sy (n := 12) (by decide) (by decide))
      have r := probe_mul h hz.1 ext et ep m hc
        (by positivity) p q
      rw [show c + (i : ℝ) * c = (↑(i + 1 : ℕ) : ℝ) * c by push_cast; ring] at r
      have b : (↑(i + 1 : ℕ) : ℝ) * c ≤ ((16 * (cutoffD K : ℝ))⁻¹) ^ 32 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hc).trans cost
      rw [List.replicate_succ]
      exact ⟨probe_shift h hK ep (by positivity) sm (interpolate h ep (by positivity) b r), π, ep,
          r⟩
  have mem (i : ℕ) (hi : i ≤ j) := (aux i hi).1
  refine ⟨run_of_values h (fun _ hz => hz.1) (fun i _ le => mem i le),?_⟩
  intro i hi
  obtain ⟨_, τ, et, q⟩ := aux i hi
  refine ⟨_, controlled_product h (S := {g}) (n := i) ?_ (by simp) ?_, τ, et,
    interpolate h et (by positivity)
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hc).trans cost) q⟩
  · intro w len all
    rw [show w = List.replicate w.length g from by
      apply List.ext_getElem
      · simp
      intro k hk _
      simpa using all w[k] (List.getElem_mem hk)]
    exact (mem _ (len.trans hi)).1
  · intro x hx
    exact (List.mem_replicate.mp hx).2

open Classical in
theorem cell_runs (hK : 1 ≤ K.base) {D j : ℕ} (hd : 0 < D)
    (cost : (j : ℝ) * (5 * (precision (branch K) D : ℝ)⁻¹) ≤ ((16 * (cutoffD K : ℝ))⁻¹) ^ 32) :
    ∃ F ⊆ A, A.card ≤ cellCount (stageMass K) (branch K) D * F.card ∧
      ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g →
        Monitored L A K g j := by
  obtain ⟨F, sub, size, close⟩ := kernel_cell h hK hd
  refine ⟨F, sub, size,?_⟩
  intro s hs t ht v m
  have hv := pad h (joined h (letter (sub hs) h) (letter (h.1.2 t (sub ht)) h)
    (by decide) m) (n := 4) (by decide) (by decide)
  obtain ⟨τ, et⟩ := extend_shift h (pad h hv (n := 12) (by decide) (by decide))
  have b := close s hs t ht v m
  exact probe_run h hK hv et (by positivity) (b τ et) cost

end BGT.Local.Paths
