/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.RelativeNet

/-! A short normal closure by stabilization starting with a large set.
The lower central term is controlled by the window criterion. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
variable {a b i j m n k r t : ℕ} {x y z : G}

open Classical in
theorem spin_normal (s : Alphabet S) (top : gen S = ⊤)
    (stable : gen (spin S T (i + 1)) ≤ gen (spin S T i)) :
    (gen (spin S T i)).Normal := by
  let H := gen (spin S T i)
  have st (x : G) (hx : x ∈ S) (y : G) (hy : y ∈ H) : x * y * x⁻¹ ∈ H := by
    refine conj_gen ?_ hy
    intro w hw
    exact stable (letter (spin_conj s (in_power s.unit hx (by decide : 0 < 1)) hw (by omega)))
  constructor
  intro y hy x
  have g : x ∈ gen S := top.symm ▸ (Subgroup.mem_top x)
  refine s.induction_left (p := fun v => v * y * v⁻¹ ∈ H) (by simpa) ?_ g
  intro v hv w hw
  rw [show v * w * y * (v * w)⁻¹ = v * (w * y * w⁻¹) * v⁻¹ by group]
  exact st v hv _ hw

open Classical in
theorem normal_stage (s : Alphabet S) (top : gen S = ⊤) (sub : T ⊆ S ^ b)
    (bd : (S ^ ((2 * k + b) * k + b)).card < 2 ^ k * T.card) :
    ∃ i < k, (gen (spin S T i)).Normal := by
  by_contra! h
  let R := 2 * k + b
  have aux (i : ℕ) (hi : i ≤ k) :
      ∃ C ⊆ S ^ (R * i + b), (∀ c ∈ C, c ∈ gen (spin S T i)) ∧ C.card = 2 ^ i * T.card := by
    induction i with
    | zero =>
      exact ⟨T, by simpa, fun _ e => letter (spin_base s e), by simp⟩
    | succ i ih =>
      obtain ⟨C, cs, g, size⟩ := ih (by omega)
      have ex : ∃ x ∈ spin S T (i + 1), x ∉ gen (spin S T i) := by
        by_contra! no
        exact h i hi (spin_normal s top (gen_le.mpr no))
      obtain ⟨x, hx, out⟩ := ex
      refine ⟨C ∪ C.image (fun y => x * y),?_,?_,?_⟩
      · rw [Nat.mul_succ]
        apply union_subset (cs.trans (pow_subset_pow_right s.unit (by omega)))
        intro t ht
        obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
        exact mem_power_le s.unit (spin_sub s sub _ hx) (cs hy) (by unfold R; omega)
      · have grow := gen_mono (spin_mono (T := T) s (Nat.le_succ i))
        intro t ht
        rcases mem_union.mp ht with e|e
        · exact grow (g _ e)
        obtain ⟨y, hy, rfl⟩ := mem_image.mp e
        exact (gen _).mul_mem (letter hx) (grow (g _ hy))
      rw [extend_code out g, size, pow_succ', mul_assoc]
  obtain ⟨C, cs, _, size⟩ := aux k le_rfl
  exact bd.not_ge (size.symm.le.trans (card_le_card cs))


open Classical in
theorem narrow_small (s : Alphabet S) (it : i ≤ t)
    (hx : x ∈ spin S (narrow S (500 * t) b) i) (hy : y ∈ S ^ (60 * (2 * t))) :
    y⁻¹ * x ^ m * y ∈ S ^ (8 * b * m) := by
  obtain ⟨z, hz, g, hg, rfl⟩ := mem_spin.mp hx
  have e := (mem_filter.mp hg).2 (z⁻¹ * y)
    (mem_power_le s.unit (inv_power s.inv hz) hy (by omega))
  rw [show (z⁻¹ * y)⁻¹ * g * (z⁻¹ * y) = y⁻¹ * (z * g * z⁻¹) * y by group] at e
  have p := repeated e m
  have a : (y⁻¹ * (z * g * z⁻¹) * y) ^ m = y⁻¹ * (z * g * z⁻¹) ^ m * y := by
    simpa only [inv_inv] using (conj_pow (a := y⁻¹) (b := z * g * z⁻¹) (i := m))
  rwa [a] at p

open Classical in
private theorem narrow_moves (s : Alphabet S) (it : i ≤ t) {p d : ℕ}
    (lower : t ≤ p) (upper : p ≤ 2 * t) (step : 8 * b * m ≤ d) (cap : d ≤ t)
    (hx : x ∈ spin S (narrow S (500 * t) b) i) {U V W : Finset G}
    (radius : U = S ^ p) (inner : V = (S ^ p) ^ 60) (outer : W = S ^ (p + d)) :
    x ^ m ∈ U ∧ ∀ y ∈ V, ∀ z ∈ U, y⁻¹ * x ^ m * y * z ∈ W := by
  refine ⟨?_, ?_⟩
  · have at_unit := narrow_small (m := m) s it hx (one_mem_pow s.unit)
    rw [inv_one, one_mul, mul_one] at at_unit
    rw [radius]
    exact s.pad at_unit (step.trans (cap.trans lower))
  intro y hy z hz
  rw [inner, ← pow_mul] at hy
  have conjugate := narrow_small (m := m) s it hx (s.pad hy (by omega))
  rw [radius] at hz
  rw [outer]
  exact mem_power_le s.unit conjugate hz (by omega)

open Classical in
theorem narrow_down (s : Alphabet S) (k2 : 2 ≤ k) (it : i ≤ t)
    (room : (k ^ monitoringEndpointExponent + 1) * (8 * b * k ^ monitoringExponent) ≤ t)
    (bd : (S ^ (1000 * t)).card ≤ k * (S ^ t).card) :
    FiniteDown (gen (spin S (narrow S (500 * t) b) i)) := by
  let d := 8 * b * k ^ monitoringExponent
  let f := fun j => t + j * d
  let A := fun j => S ^ (f j)
  have fmono : Monotone f := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have mono : Monotone A := fun _ _ h => pow_subset_pow_right s.unit (fmono h)
  have hi {j : ℕ} (hj : j ≤ k ^ monitoringEndpointExponent) : f j ≤ 2 * t := by
    have e := (Nat.mul_le_mul_right d (hj.trans (Nat.le_succ _))).trans room
    unfold f
    omega
  have pos : 0 < (A 0).card := card_pos.mpr ⟨_, one_mem_pow s.unit⟩
  have bot : (S ^ t).card ≤ (A 0).card := by simp [A, f]
  have main := bd.trans (Nat.mul_le_mul_left _ bot)
  have le : f (k ^ monitoringEndpointExponent) ≤ 1000 * t := by
    have a := hi (le_refl (k ^ monitoringEndpointExponent))
    omega
  obtain ⟨a, ha, e⟩ := boundary_step mono pos (by omega : 0 < k)
    ((card_le_card (pow_subset_pow_right s.unit le)).trans main)
  have fa := hi ha.le
  have vol : ((A a) ^ 200).card ≤ k * (A a).card := by
    unfold A
    rw [← pow_mul]
    exact (card_le_card (pow_subset_pow_right s.unit (by omega : f a * 200 ≤ 1000 * t))).trans
      (main.trans (Nat.mul_le_mul_left k (card_le_card (mono (Nat.zero_le a)))))
  have cap : d ≤ t :=
    (Nat.le_mul_of_pos_left d (Nat.succ_pos (k ^ monitoringEndpointExponent))).trans room
  have next : f a + d = f (a + 1) := by
    unfold f
    rw [Nat.succ_mul a d, add_assoc]
  apply Small.finite_by_nil k2 (spin_alpha s (narrow_alpha s _ _) i) (s.power (f a)) vol e
  intro x hx m hm
  exact narrow_moves s it (Nat.le_add_right _ _) fa (Nat.mul_le_mul_left _ hm) cap hx
    rfl rfl (congrArg (fun p => S ^ p) next.symm)

end BGT.Gap
