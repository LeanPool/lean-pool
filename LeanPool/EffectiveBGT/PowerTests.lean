/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Second

/-! # Power tests in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

open Classical in
/-- The totalized local conjugate of `x` by `u`. -/
def conjugate (L : Local G) (u x : G) := L.total (L.total u x) (L.inv u)

variable (h : L.Covered K A)
include h

open Classical in
theorem near_assoc {a b c : G} (ha : a ∈ L.power A 4) (hb : b ∈ L.power A 4)
    (hc : c ∈ L.power A 4) :
    L.total (L.total a b) c = L.total a (L.total b c) := by
  have p := total_mul h ha hb (by decide)
  have r := total_mul h hb hc (by decide)
  exact L.assoc p r (total_mul h (joined h ha hb (by decide) p) hc (by decide))
    (total_mul h ha (joined h hb hc (by decide) r) (by decide))

open Classical in
theorem undo_total {a b : G} (ha : a ∈ L.power A 4) (hb : b ∈ L.power A 4) :
    L.total (L.total b (L.inv a)) a = b := by
  rw [near_assoc h hb (inverse_power h ha (by decide)) ha, L.total_eq (L.leftInv _),
    L.total_eq (L.right _)]

namespace Tests

variable (T : Tests L A K)
open Classical in
/-- The points in the fourth local power with test cost at most `r`. -/
def ball (r : ℝ) : Set G := {x | x ∈ L.power A 4 ∧ T.q x ≤ r}

open Classical in
omit h in
theorem ball_mono {a b : ℝ} (le : a ≤ b) : T.ball a ⊆ T.ball b :=
  fun _ e => ⟨e.1, e.2.trans le⟩

open Classical in
theorem unit {r : ℝ} (hr : 0 ≤ r) : L.e ∈ T.ball r :=
  ⟨identity_mem h 4 (by decide) (by decide), T.zero.le.trans hr⟩

open Classical in
theorem inverse {r : ℝ} {a : G} (ha : a ∈ T.ball r) : L.inv a ∈ T.ball r :=
  ⟨inverse_power h ha.1 (by decide), (T.inv (pad h ha.1 (by decide) (by decide))).le.trans ha.2⟩

open Classical in
theorem symm {r : ℝ} (hr : 0 ≤ r) : L.Symmetric (T.ball r) :=
  ⟨T.unit h hr, fun _ ha => T.inverse h ha⟩

open Classical in
theorem binary {r s : ℝ} {a b : G} (ha : a ∈ T.ball r) (hb : b ∈ T.ball s)
    (budget : r + s ≤ 200) : L.total a b ∈ T.ball (r + s) := by
  have m := total_mul h ha.1 hb.1 (by decide)
  have bd := (T.add (pad h ha.1 (by decide) (by decide))
    (pad h hb.1 (by decide) (by decide)) m).trans (add_le_add ha.2 hb.2)
  exact ⟨T.detect (pad h (joined h ha.1 hb.1 (by decide) m) (by decide) (by decide))
    (bd.trans budget), bd⟩

open Classical in
theorem fold {r : ℝ} (hr : 0 ≤ r) (w : List G) (mem : ∀ a ∈ w, a ∈ T.ball r)
    (budget : (w.length : ℝ) * r ≤ 200) :
    L.val w ∈ T.ball (w.length * r) := by
  induction w with
  | nil => simpa [val] using T.unit h (r := 0) le_rfl
  | cons a w ih =>
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm] at budget ⊢
    exact T.binary h (mem a (by simp)) (ih (fun x hx => mem x (by simp [hx]))
      (by linarith)) budget

open Classical in
theorem product {r : ℝ} (hr : 0 ≤ r) (w : List G) (mem : ∀ a ∈ w, a ∈ T.ball r)
    (budget : (w.length : ℝ) * r ≤ 200) :
    L.Product w (L.val w) ∧ L.val w ∈ T.ball (w.length * r) := by
  refine ⟨controlled_product h (S := T.ball r) ?_ le_rfl mem, T.fold h hr w mem budget⟩
  intro u l m
  exact (T.fold h hr u m ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) hr).trans budget)).1

open Classical in
theorem domain {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (budget : (n : ℝ) * r ≤ 200) :
    L.Domain (T.ball r) n ∧ L.power (T.ball r) n ⊆ T.ball (n * r) := by
  constructor
  · rintro w ⟨l, m⟩
    exact ⟨_, (T.product h hr w m (by rwa [l])).1⟩
  · rintro a ⟨w, ⟨l, m⟩, p⟩
    rw [← product_val p, ← l]
    exact T.fold h hr w m (by rwa [l])

open Classical in
theorem power_ball {r : ℝ} {a : G} (ha : a ∈ T.ball r)
    {i : ℕ} (budget : (i : ℝ) * r ≤ 200) :
    L.val (List.replicate i a) ∈ T.ball (i * r) := by
  simpa only [List.length_replicate] using T.fold h ((T.nonneg a).trans ha.2)
    (List.replicate i a) (fun b hb => (List.mem_replicate.mp hb).2.symm ▸ ha)
    (by simpa)

open Classical in
theorem power_test {g : G} (p : Run L (L.power (T.ball 1) 100) g (testLength K)) :
    g ∈ T.ball 1 := by
  have pos := testLength_pos K
  have sub : L.power (T.ball 1) 100 ⊆ T.ball 100 := by
    simpa using (T.domain h (r := 1) (n := 100) zero_le_one (by norm_num)).2
  have run : Run L (T.ball 100) g (testLength K) := by
    intro i hi le
    obtain ⟨a, ha, e⟩ := p i hi le
    exact ⟨a, sub ha, e⟩
  obtain ⟨a, ha, e⟩ := run 1 le_rfl pos
  exact ⟨e.single L ▸ ha.1, (T.sharp pos run).trans_eq (div_self (by positivity))⟩

open Classical in
theorem conj_bound {u x : G} (hu : u ∈ T.ball 4) (hx : x ∈ T.ball 4) :
    conjugate L u x ∈ T.ball 12 :=
  T.ball_mono (by norm_num : (4 : ℝ) + 4 + 4 ≤ 12)
    (T.binary h (T.binary h hu hx (by norm_num)) (T.inverse h hu) (by norm_num))

open Classical in
theorem conjugate_power {u x : G} (hu : u ∈ T.ball 4) (hx : x ∈ T.ball 4)
    {i : ℕ} (powers : ∀ n ≤ i, L.val (List.replicate n x) ∈ T.ball 4) :
    L.val (List.replicate i (conjugate L u x)) =
      conjugate L u (L.val (List.replicate i x)) := by
  induction i with
  | zero =>
    change L.e = L.total (L.total u L.e) (L.inv u)
    rw [L.total_eq (L.right _), L.total_eq (L.rightInv _)]
  | succ i ih =>
    let y := L.val (List.replicate i x)
    have hy : y ∈ T.ball 4 := powers i (by omega)
    have nux := (T.binary h hu hx (by norm_num)).1
    have nuy := (T.binary h hu hy (by norm_num)).1
    have nc := (T.conj_bound h hu hx).1
    have nv := (T.inverse h hu).1
    rw [List.replicate_succ, List.replicate_succ]
    change L.total _ (L.val (List.replicate i (conjugate L u x))) =
      conjugate L u (L.total x y)
    rw [ih (fun n hn => powers n (by omega))]
    change L.total (conjugate L u x) (L.total (L.total u y) (L.inv u)) = _
    rw [← near_assoc h nc nuy nv, ← near_assoc h nc hu.1 hy.1]
    unfold conjugate
    rw [undo_total h hu.1 nux, near_assoc h hu.1 hx.1 hy.1]

open Classical in
theorem conjugate_test {u x : G} (hu : u ∈ T.ball 4) {j : ℕ} (hj : 0 < j)
    (run : Run L (T.ball 4) x j) :
    conjugate L u x ∈ T.ball ((testLength K : ℝ) / j) := by
  have powers (i : ℕ) (hi : i ≤ j) : L.val (List.replicate i x) ∈ T.ball 4 := by
    by_cases z : i = 0
    · subst i; exact T.unit h (by norm_num)
    obtain ⟨a, ha, p⟩ := run i (by omega) hi
    rwa [product_val p]
  have hx : x ∈ T.ball 4 := by
    have a := powers 1 hj
    change L.total x L.e ∈ T.ball 4 at a
    rwa [L.total_eq (L.right _)] at a
  refine ⟨(T.conj_bound h hu hx).1, T.sharp hj (run_of_values h (S := T.ball 100)
    (fun _ hz => hz.1) ?_)⟩
  intro i _ hi
  rw [T.conjugate_power h hu hx (fun n le => powers n (le.trans hi))]
  exact T.ball_mono (by norm_num : (12 : ℝ) ≤ 100) (T.conj_bound h hu (powers i hi))

open Classical in
/-- Conjugates of the elements that admit a run of length `M` in the unit test ball. -/
def factors (M : ℕ) : Set G :=
  {z | ∃ u ∈ L.power (T.ball 1) 4, ∃ x, Run L (T.ball 1) x M ∧ conjugate L u x = z}

open Classical in
/-- The second power test, including all subproducts, for any target
number N of conjugated factors. -/
theorem product_test {N : ℕ} (hn : 0 < N) (w : List G) (len : w.length ≤ N)
    (mem : ∀ a ∈ w, a ∈ T.factors (testLength K * N)) :
    L.Product w (L.val w) ∧ L.val w ∈ T.ball 1 := by
  have hp := testLength_pos K
  have sub : L.power (T.ball 1) 4 ⊆ T.ball 4 := by
    simpa using (T.domain h (r := 1) (n := 4) zero_le_one (by norm_num)).2
  have each (a : G) (ha : a ∈ w) : a ∈ T.ball (N : ℝ)⁻¹ := by
    obtain ⟨u, hu, x, run, rfl⟩ := mem a ha
    have r : Run L (T.ball 4) x (testLength K * N) := by
      intro i lo hi
      obtain ⟨b, hb, p⟩ := run i lo hi
      exact ⟨b, T.ball_mono (by norm_num : (1 : ℝ) ≤ 4) hb, p⟩
    apply T.ball_mono _ (T.conjugate_test h (sub hu) (Nat.mul_pos hp hn) r)
    rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)
  have cost : (w.length : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact Nat.cast_le.mpr len
  obtain ⟨p, hp'⟩ := T.product h (by positivity) w each (cost.trans (by norm_num))
  exact ⟨p, T.ball_mono cost hp'⟩

end Tests
end BGT.Local.Paths

namespace BGT.Local.Paths
open Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

open Classical in
theorem Tests.ball_finite (h : L.Covered K A) (T : Tests L A K) (r : ℝ) :
    (T.ball r).Finite :=
  (finite_window h).subset (fun _ hx => pad h hx.1 (by decide) (by decide))

open Classical in
theorem Tests.ball_size (h : L.Covered K A) (T : Tests L A K) {n : ℕ} (hn : 0 < n)
    {B : Finset G} (sub : T.ball (n : ℝ)⁻¹ ⊆ B) :
    A.card ≤ coverCount K n * B.card := by
  obtain ⟨F, small, size, close⟩ := T.dense n hn
  have pos : 0 < A.card := Finset.card_pos.mpr ⟨L.e, h.1.1⟩
  have fpos : F.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, mul_zero] at size
    omega
  obtain ⟨t, ht⟩ := fpos
  have hi := letter (h.1.2 t (small ht)) h
  let f := fun s => L.total s (L.inv t)
  have m (s : G) (hs : s ∈ F) : L.mul s (L.inv t) (f s) :=
    total_mul h (letter (small hs) h) hi (by decide)
  have undo (s : G) (hs : s ∈ F) : L.total (f s) t = s :=
    undo_total h (pad h (letter (small ht) h) (by decide) (by decide))
      (pad h (letter (small hs) h) (by decide) (by decide))
  have inj : Set.InjOn f F := by
    intro x hx y hy e
    exact (undo x hx).symm.trans ((congrArg (fun z => L.total z t) e).trans (undo y hy))
  refine size.trans (Nat.mul_le_mul_left _ ?_)
  rw [← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
  exact sub ⟨pad h (joined h (letter (small hs) h) hi (by decide) (m s hs))
    (by decide) (by decide), close s hs t ht _ (m s hs)⟩

open Classical in
/-- Both power tests, with a large finite symmetric witness obtained
directly from the approximate group and a uniform covering constant. -/
theorem power_tests (hK : 1 ≤ K.base) (h : L.Covered K A) :
    ∃ B : Finset G, L.Symmetric B ∧ A.card ≤ coverCount K 1 * B.card ∧
      L.Domain B 200 ∧ L.power B 200 ⊆ L.power A 4 ∧
      (∀ g, Run L (L.power B 100) g (testLength K) → g ∈ B) ∧
      ∀ N : ℕ, 0 < N → ∀ w : List G, w.length ≤ N →
        (∀ z ∈ w, ∃ u ∈ L.power B 4, ∃ x, Run L B x (testLength K * N) ∧ conjugate L u x = z) →
        L.Product w (L.val w) ∧ L.val w ∈ B := by
  obtain ⟨T⟩ := tests_exist hK h
  let B := (T.ball_finite h 1).toFinset
  have e : (B : Set G) = T.ball 1 := Set.Finite.coe_toFinset _
  have bound := T.ball_size h (n := 1) (by decide) (B := B) (by rw [e]; simp)
  have d := T.domain h zero_le_one (n := 200) (by norm_num)
  refine ⟨B,?_, bound,?_,?_,?_,?_⟩
  · rw [e]; exact T.symm h zero_le_one
  · rw [e]; exact d.1
  · rw [e]; exact fun _ hx => (d.2 hx).1
  · rw [e]
    intro g r
    exact show g ∈ (B : Set G) from e.symm ▸ T.power_test h r
  · rw [e]
    intro N pos w len mem
    obtain ⟨p, hp⟩ := T.product_test h pos w len mem
    exact ⟨p, show L.val w ∈ (B : Set G) from e.symm ▸ hp⟩
end BGT.Local.Paths
