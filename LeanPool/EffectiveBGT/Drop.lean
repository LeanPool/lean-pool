/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Rescale

/-! # Drop in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart
variable {G : Type} {L : Local G} {C : Chart L}

open Classical in
theorem dist_zero (C : Chart L) {x y : G} (hx : C.d x ≤ 1) (hy : C.d y ≤ 1) :
    C.dist x y = 0 ↔ x = y := by
  constructor
  · intro p
    have m := C.binary (x := L.inv x) (y := y) (by rw [C.inv]; linarith)
    rw [(C.zero _).mp p] at m
    exact C.cancel.1 _ trivial _ trivial _ trivial _ trivial (L.leftInv _) m
  rintro rfl
  rw [dist, L.total_eq (L.leftInv _), C.unit]

open Classical in
theorem power_dist (C : Chart L) {u : G} {k l : ℤ}
    (hk : C.bill u k ≤ 1 / 10) (hl : C.bill u l ≤ 1 / 10) :
    99 / 100 * C.bill u (-k + l) ≤ C.dist (L.zpower u k) (L.zpower u l) := by
  have b := C.bill_add u (-k) l
  rw [bill_neg] at b
  rw [dist, C.power_neg hk, C.power_add (by rw [bill_neg]; linarith)]
  exact C.power_ge (by linarith)

open Classical in
theorem nat_power_dist (C : Chart L) {u : G} {s : ℝ} {M k l : ℕ}
    (step : 2 * s ≤ (M : ℝ) * C.d u)
    (hk : C.bill u (↑(k * M : ℕ)) ≤ 1 / 10) (hl : C.bill u (↑(l * M : ℕ)) ≤ 1 / 10)
    (ne : k ≠ l) : s ≤ C.dist (L.zpower u (k * M : ℕ)) (L.zpower u (l * M : ℕ)) := by
  have lo : (M : ℝ) ≤ |((-(↑(k * M : ℕ) : ℤ)+↑(l * M : ℕ) : ℤ) : ℝ)| := by
    push_cast
    rcases lt_or_gt_of_ne ne with a|a
    · have b : (k : ℝ) + 1 ≤ l := by exact_mod_cast a
      linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) M),
        le_abs_self (-(k * M : ℝ) + l * M)]
    have b : (l : ℝ) + 1 ≤ k := by exact_mod_cast a
    linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) M),
      neg_le_abs (-(k * M : ℝ) + l * M)]
  refine le_trans ?_ (C.power_dist hk hl)
  unfold bill
  linarith only [step, mul_le_mul_of_nonneg_right lo (C.nn u),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (C.nn u)]

open Classical in
theorem dyadic_index {t m : ℝ} (hm : m ≤ t) (n : ℕ) :
    ∃ k ≤ n, m ≤ t / 2 ^ k ∧ (k = n ∨ t / 2 ^ k ≤ 2 * m) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k, l, p, e|e⟩ := ih
    · subst k
      by_cases b : m ≤ t / 2 ^ (n + 1)
      · exact ⟨_, le_rfl, b, Or.inl rfl⟩
      rw [pow_succ, ← div_div] at b
      exact ⟨n, by omega, p, Or.inr (by linarith)⟩
    exact ⟨k, by omega, p,.inr e⟩

namespace Direction
variable (U : C.Direction)

open Classical in
theorem lift_pi {x : U.Q} {k : ℤ} (le : C.d (U.rep x) + 2 * C.bill U.u k ≤ 1 / 20000) :
    U.pi (L.total (U.rep x) (L.zpower U.u k)) = x := by
  have a := C.nn (U.rep x)
  have p := C.power_le (u := U.u) (k := k) (by linarith)
  have z := C.total_le (x := U.rep x) (y := L.zpower U.u k) (by linarith)
  exact ((U.pi_eq (U.small_rep x) (by linarith : C.d (L.total (U.rep x)
    (L.zpower U.u k)) ≤ 1 / 10000)).mpr ⟨k, by linarith, rfl⟩).symm.trans (U.pi_rep x)

open Classical in
theorem dist_pi {x y : G} (hx : C.d x ≤ 1 / 100000) (hy : C.d y ≤ 1 / 100000) :
    U.nextChart.dist (U.pi x) (U.pi y) ≤ 300000000 * C.dist x y := by
  have a : C.d (L.inv x) ≤ 1 / 10000 := by rw [C.inv]; linarith
  have p : C.d (L.total (L.inv x) y) ≤ 1 / 10000 :=
    (C.total_le (by rw [C.inv]; linarith)).trans (by rw [C.inv]; linarith)
  change U.norm (U.quotient.total (U.flip (U.pi x)) (U.pi y)) ≤ _
  rw [U.flip_pi (by linarith), U.pi_mul a (by linarith) p]
  exact U.norm_pi p

open Classical in
theorem enlarge {a : ℝ} (pos : 0 < a) (le : a ≤ 1 / 10) {n : ℕ}
    {α : Type} {f : α → U.Q} (p : U.nextChart.Packed a (a / 2 ^ n) f)
    {k : ℕ} (hm : C.d U.u ≤ (a / 25000000) / 2 ^ k)
    (cut : k = n ∨ (a / 25000000) / 2 ^ k ≤ 2 * C.d U.u) :
    ∃ g : α × Fin (2 ^ k) → G,
      C.Packed (16 * (a / 25000000)) ((16 * (a / 25000000)) / 2 ^ (k + 8)) g := by
  let t := a / 25000000
  let s := t / 2 ^ k
  let m := C.d U.u
  let M := ⌈2 * s / m⌉₊
  have hp : 0 < s := by unfold s t; positivity
  have mp : 0 < m := U.pos
  have tm : m ≤ s := hm
  have low : 2 * s ≤ (M : ℝ) * m := (div_le_iff₀ mp).mp (Nat.le_ceil _)
  have hi : (M : ℝ) * m ≤ 3 * s := by
    have b : (M : ℝ) < 2 * s / m + 1 := Nat.ceil_lt_add_one (by positivity)
    have c := (lt_div_iff₀ mp).mp (by linarith : (M : ℝ) - 1 < 2 * s / m)
    linarith
  have nt : 0 < t := by unfold t; positivity
  have tiny : t ≤ 1 / 250000000 := by unfold t; linarith
  let j := fun i : Fin (2 ^ k) => (↑(i.val * M : ℕ) : ℤ)
  let g := fun x : α × Fin (2 ^ k) => L.total (U.rep (f x.1)) (L.zpower U.u (j x.2))
  have bill (i : Fin (2 ^ k)) : C.bill U.u (j i) ≤ 3 * t := by
    unfold j
    rw [C.bill_nat, Nat.cast_mul, mul_assoc]
    have b : (i.val : ℝ) ≤ 2 ^ k := by exact_mod_cast i.isLt.le
    refine (mul_le_mul b hi (mul_nonneg (by positivity) mp.le) (by positivity)).trans_eq ?_
    unfold s
    field_simp
  have bd (i : α) : C.d (U.rep (f i)) ≤ t := by
    have b : U.norm (f i) ≤ a := p.1 i
    unfold t
    linarith [U.norm_lower (f i)]
  have gp (i : α × Fin (2 ^ k)) : U.pi (g i) = f i.1 :=
    U.lift_pi (by linarith [bd i.1, bill i.2])
  have size (i : α × Fin (2 ^ k)) : C.d (g i) ≤ 16 * t := by
    have b := C.power_le (u := U.u) (k := j i.2) (by linarith [bill i.2])
    have u := bd i.1
    have v := bill i.2
    exact (C.total_le (by linarith)).trans (by linarith)
  refine ⟨g, size,?_⟩
  intro x y close
  have hx : C.d (g x) ≤ 1 / 100000 := by linarith [size x]
  have hy : C.d (g y) ≤ 1 / 100000 := by linarith [size y]
  have eq : 16 * (a / 25000000) / 2 ^ (k + 8) = s / 16 := by unfold s t; rw [pow_add]; ring
  rw [eq] at close
  have first : x.1 = y.1 := by
    rcases cut with e | e
    · have b := U.dist_pi hx hy
      rw [gp, gp] at b
      apply p.2
      have u : a / 2 ^ n = 25000000 * s := by unfold s t; rw [e]; ring
      rw [u]
      linarith
    have z : C.dist (g x) (g y) = 0 := by
      by_contra ne
      have low := U.minimal _ (mt (C.zero (L.total (L.inv (g x)) (g y))).mpr ne)
      change C.d U.u ≤ C.dist (g x) (g y) at low
      change s ≤ 2 * C.d U.u at e
      linarith [U.pos]
    have d := (C.dist_zero (hx.trans (by norm_num)) (hy.trans (by norm_num))).mp z
    apply p.2
    rw [← gp x, ← gp y, d, dist, U.quotient.total_eq (U.quotient.leftInv _), U.nextChart.unit]
    positivity
  refine Prod.ext first (Fin.ext ?_)
  by_contra ne
  have b := bill x.2
  have c := bill y.2
  have l := C.power_le (b.trans (by linarith))
  have r := C.power_le (c.trans (by linarith))
  change C.dist (L.total (U.rep (f x.1)) (L.zpower U.u (j x.2)))
    (L.total (U.rep (f y.1)) (L.zpower U.u (j y.2))) < _ at close
  rw [first, C.left_isometry (by linarith [bd y.1])] at close
  have lower := C.nat_power_dist low (b.trans (by linarith)) (c.trans (by linarith)) ne
  exact (not_lt_of_ge lower) (lt_of_lt_of_le close (by linarith))

end Direction
end BGT.Local.Chart

namespace BGT.Local.Chart
variable {G : Type} {L : Local G} {C : Chart L}

open Classical in
theorem Direction.drop (U : C.Direction) {D P : ℕ} (hP : 0 < P) (pack : C.Packing (D + 1) P) :
    U.nextChart.Packing D (P * (2 ^ 8) ^ (D + 1)) := by
  intro n a pos le α inst f hf
  by_cases b : C.d U.u ≤ a / 25000000
  · obtain ⟨k, kn, hm, cut⟩ := dyadic_index b n
    obtain ⟨g, pg⟩ := U.enlarge pos le hf hm cut
    have size := pack (k + 8) (16 * (a / 25000000)) (by positivity) (by linarith) g pg
    rw [Fintype.card_prod, Fintype.card_fin, pow_add (2 : ℕ) k 8, mul_pow (2 ^ k), pow_succ (2 ^
        k)] at size
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ k)
    refine size.trans ?_
    have e : (2 ^ k : ℕ) ^ D ≤ (2 ^ n) ^ D :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) kn) _
    calc
      _ = P * (2 ^ 8) ^ (D + 1) * (2 ^ k) ^ D * 2 ^ k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)
  have zero (i : α) : f i = U.quotient.e := by
    have h : U.norm (f i) ≤ a := hf.1 i
    have z : U.rep (f i) = L.e := by
      by_contra ne
      linarith [U.minimal _ ne, U.norm_lower (f i)]
    exact (U.pi_rep _).symm.trans (congrArg U.pi z)
  have : Subsingleton α := ⟨fun i j => hf.2 i j (by
    rw [zero, zero, dist, U.quotient.total_eq (U.quotient.leftInv _), U.nextChart.unit]
    positivity)⟩
  exact (Fintype.card_le_one_iff_subsingleton.mpr inferInstance).trans
    (Nat.one_le_iff_ne_zero.mpr (by positivity))

open Classical in
theorem Direction.base (U : C.Direction) {P : ℕ} (pack : C.Packing 0 P) :
    1 / 100 < (P : ℝ) * C.d U.u := by
  by_contra! le
  have hp := U.pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1 : ℝ) / 2 < 1)
  let f := fun i : Fin (P + 1) => L.zpower U.u i.val
  have b (i : Fin (P + 1)) : C.bill U.u i.val ≤ 1 / 100 := by
    rw [bill_nat]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hp.le).trans le
  have p : C.Packed (1 / 50) ((1 / 50) / 2 ^ n) f := by
    refine ⟨fun i => (C.power_le ((b i).trans (by norm_num))).trans (by linarith [b i]),?_⟩
    intro i j close
    apply Fin.ext
    by_contra ne
    have step : 2 * ((1 / 50 : ℝ) / 2 ^ n) ≤ (↑(1 : ℕ) : ℝ) * C.d U.u := by
      rw [one_div, inv_pow] at hn
      rw [div_eq_mul_inv, Nat.cast_one]
      linarith
    have r := C.nat_power_dist (u := U.u) step
      (k := i.val) (l := j.val) (by rw [mul_one]; exact (b i).trans (by norm_num))
      (by rw [mul_one]; exact (b j).trans (by norm_num)) ne
    rw [mul_one, mul_one] at r
    exact (not_lt_of_ge r) close
  have q := pack n _ (by norm_num) (by norm_num) f p
  simp at q

end BGT.Local.Chart
