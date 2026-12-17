/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Basic
public import Mathlib.Tactic.Ring

/-! # Finite observations of ordinary Liouville samples

The two natural-number inputs are the scale and the sampled integer. A site of a
sign query is its rational intercept divided by its positive integral slope.
-/

@[expose] public section

namespace Chowla.Law

/-- A real observation formed from finite residue and time tests, together with
Liouville queries at sites from `J`. -/
inductive Reads (J : Finset ℚ) : (ℕ → ℕ → ℝ) → Prop where
  | const (a : ℝ) : Reads J (fun _ _ => a)
  | residue (q : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
      Reads J (fun _ n => F (n % q))
  | threshold (a b : ℕ) (c : ℤ) :
      Reads J (fun X n => if (a : ℤ) * n ≤ (b : ℤ) * X + c then 1 else 0)
  | sign (a : ℕ) (c : ℤ) (ha : 0 < a) (hc : (c : ℚ) / a ∈ J) :
      Reads J (fun _ n => L (((a : ℤ) * n + c).toNat))
  | map {f : ℕ → ℕ → ℝ} (hf : Reads J f) (F : ℝ → ℝ) :
      Reads J (fun X n => F (f X n))
  | map₂ {f g : ℕ → ℕ → ℝ} (hf : Reads J f) (hg : Reads J g) (F : ℝ → ℝ → ℝ) :
      Reads J (fun X n => F (f X n) (g X n))

/-- The observation can be read without querying any sign in `E`. -/
def Exterior (E : Finset ℚ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ J : Finset ℚ, Disjoint J E ∧ Reads J f

variable {J K E : Finset ℚ} {f g : ℕ → ℕ → ℝ}

namespace Reads

theorem mono (hf : Reads J f) (hJK : J ⊆ K) : Reads K f := by
  induction hf with
  | const a => exact .const a
  | residue q hq F => exact .residue q hq F
  | threshold a b c => exact .threshold a b c
  | sign a c ha hc => exact .sign a c ha (hJK hc)
  | map _ F ih => exact ih.map F
  | map₂ _ _ F ih ig => exact ih.map₂ ig F

theorem add (hf : Reads J f) (hg : Reads J g) :
    Reads J (fun X n => f X n + g X n) := hf.map₂ hg (· + ·)

theorem sub (hf : Reads J f) (hg : Reads J g) :
    Reads J (fun X n => f X n - g X n) := hf.map₂ hg (· - ·)

theorem mul (hf : Reads J f) (hg : Reads J g) :
    Reads J (fun X n => f X n * g X n) := hf.map₂ hg (· * ·)

theorem neg (hf : Reads J f) : Reads J (fun X n => -f X n) := hf.map (-·)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Reads J (F i)) :
    Reads J (fun X n => ∑ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Reads.const (J := J) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Reads J (F i)) :
    Reads J (fun X n => ∏ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Reads.const (J := J) 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).mul
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem finite_range (hf : Reads J f) :
    (Set.range (Function.uncurry f)).Finite := by
  induction hf with
  | const a =>
    exact (Set.finite_singleton a).subset (by rintro _ ⟨x, rfl⟩; rfl)
  | residue q hq F =>
    refine ((Finset.range q).finite_toSet.image F).subset ?_
    rintro _ ⟨⟨X, n⟩, rfl⟩
    exact ⟨n % q, Finset.mem_range.mpr (Nat.mod_lt _ hq), rfl⟩
  | threshold a b c =>
    refine (Set.Finite.insert (1 : ℝ) (Set.finite_singleton 0)).subset ?_
    rintro _ ⟨⟨X, n⟩, rfl⟩
    change (if (a : ℤ) * n ≤ (b : ℤ) * X + c then (1 : ℝ) else 0) ∈ _
    split <;> simp
  | sign a c ha hc =>
    refine (Set.Finite.insert (0 : ℝ) (Set.Finite.insert 1 (Set.finite_singleton (-1)))).subset ?_
    rintro _ ⟨⟨X, n⟩, rfl⟩
    change L (((a : ℤ) * n + c).toNat) ∈ _
    generalize ((a : ℤ) * n + c).toNat = m
    by_cases hm : m = 0
    · simp [hm, L]
    · rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors m) with h | h <;>
        simp [L, ArithmeticFunction.liouville_apply hm, h]
  | map _ F ih =>
    refine (ih.image F).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  | map₂ _ _ F ih ig =>
    refine ((ih.prod ig).image (Function.uncurry F)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(_, _), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩

end Reads

namespace Reads

private theorem nat_mul_toNat (d : ℕ) (u : ℤ) :
    ((d : ℤ) * u).toNat = d * u.toNat := by
  rcases le_total 0 u with hu | hu
  · rw [Int.toNat_mul (Int.natCast_nonneg _) hu, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos hu, Nat.mul_zero,
        Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hu)]

private theorem affine_residue {u d n m : ℕ} (hd : 0 < d) (v : ℤ)
    (he : (d : ℤ) * m = (u : ℤ) * n + v) (q : ℕ) :
    ((((u : ℤ) * (n % (d * q) : ℕ) + v) % (d * q : ℕ)).toNat / d) = m % q := by
  have hr : ((u : ℤ) * (n % (d * q) : ℕ) + v) % (d * q : ℕ) =
      ((u : ℤ) * n + v) % (d * q : ℕ) := by
    rw [Int.natCast_emod]
    conv_lhs => rw [Int.add_emod, Int.mul_emod, Int.emod_emod]
    conv_rhs => rw [Int.add_emod, Int.mul_emod]
  rw [hr, ← he, ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast,
      Nat.mod_mul_right_div_self, Nat.mul_div_cancel_left _ hd]

private theorem affine_threshold {u d n m : ℕ} (hd : 0 < d) (v : ℤ)
    (he : (d : ℤ) * m = (u : ℤ) * n + v) (a b X : ℕ) (c : ℤ) :
    ((↑(a * u : ℕ) : ℤ) * n ≤ (↑(d * b : ℕ) : ℤ) * X + (d * c - a * v)) ↔
      (a : ℤ) * m ≤ (b : ℤ) * X + c := by
  have hd' : (0 : ℤ) < d := by omega
  conv_rhs =>
    rw [← mul_le_mul_iff_right₀ hd', mul_left_comm (d : ℤ) (a : ℤ) (m : ℤ), he,
        mul_add, mul_add, ← mul_assoc, ← mul_assoc]
  rw [Int.natCast_mul, Int.natCast_mul]
  omega

private theorem affine_sign {u d n m : ℕ} (hd : 0 < d) (v : ℤ)
    (he : (d : ℤ) * m = (u : ℤ) * n + v) (a : ℕ) (c : ℤ) :
    L (((↑(a * u : ℕ) : ℤ) * n + (a * v + d * c)).toNat) / L d =
      L (((a : ℤ) * m + c).toNat) := by
  have eq : (↑(a * u : ℕ) : ℤ) * n + (a * v + d * c) =
      (d : ℤ) * (a * (m : ℤ) + c) := by
    rw [Int.natCast_mul, mul_add (d : ℤ), mul_left_comm (d : ℤ) (a : ℤ) (m : ℤ), he]
    ring
  have hL : L d ≠ 0 := Int.cast_ne_zero.mpr (ArithmeticFunction.liouville_ne_zero hd.ne')
  rw [eq, nat_mul_toNat, show ∀ m, L (d * m) = L d * L m from fun m => by
    simp only [L, ArithmeticFunction.liouville_apply_mul, Int.cast_mul]]
  exact mul_div_cancel_left₀ _ hL

/-- On any set where `φ(n) = (u n + v) / d` exactly, the original observation
can be read at `φ(n)` using only the transformed sites. The extension outside
that set is unspecified. -/
theorem affineOn (hf : Reads J f) {u d : ℕ} (hu : 0 < u) (hd : 0 < d)
    (v : ℤ) (φ : ℕ → ℕ) (P : ℕ → Prop)
    (he : ∀ n, P n → (d : ℤ) * φ n = (u : ℤ) * n + v) :
    ∃ g, Reads (J.image (fun r => ((d : ℚ) * r + v) / u)) g ∧
      ∀ X n, P n → g X n = f X (φ n) := by
  induction hf with
  | const a => exact ⟨_, .const a, fun _ _ _ => rfl⟩
  | residue q hq F =>
    refine ⟨_, .residue (d * q) (Nat.mul_pos hd hq)
      (fun t => F ((((u : ℤ) * t + v) % (d * q : ℕ)).toNat / d)), ?_⟩
    exact fun _ n hn => congrArg F (affine_residue hd v (he n hn) q)
  | threshold a b c =>
    refine ⟨_, .threshold (a * u) (d * b) (d * c - a * v), ?_⟩
    intro X n hn
    simp only [affine_threshold hd v (he n hn) a b X c]
  | sign a c ha hc =>
    have hm : (↑(a * v + d * c : ℤ) : ℚ) / (a * u : ℕ) ∈
        J.image (fun r => ((d : ℚ) * r + v) / u) := by
      refine Finset.mem_image.mpr ⟨(c : ℚ) / a, hc, ?_⟩
      have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
          Nat.cast_mul, div_mul_eq_div_div, add_div _ _ (a : ℚ), mul_div_cancel_left₀ _ ha',
          mul_div_assoc (d : ℚ), add_comm (v : ℚ)]
    refine ⟨_, (Reads.sign (a * u) (a * v + d * c) (Nat.mul_pos ha hu) hm).map (· / L d), ?_⟩
    exact fun _ n hn => affine_sign hd v (he n hn) a c
  | map _ F ih =>
    obtain ⟨g, hg, eg⟩ := ih
    exact ⟨_, hg.map F, fun X n hn => congrArg F (eg X n hn)⟩
  | map₂ _ _ F ih ih' =>
    obtain ⟨g, hg, eg⟩ := ih
    obtain ⟨g', hg', eg'⟩ := ih'
    exact ⟨_, hg.map₂ hg' F, fun X n hn => congrArg₂ F (eg X n hn) (eg' X n hn)⟩

end Reads

namespace Reads

/-- Restrict a pullback to a readable domain and set it to zero elsewhere. -/
theorem affine (hf : Reads J f) {u d : ℕ} (hu : 0 < u) (hd : 0 < d)
    (v : ℤ) (φ : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (he : ∀ n, P n → (d : ℤ) * φ n = (u : ℤ) * n + v)
    (hP : Reads ∅ (fun _ n => if P n then 1 else 0)) :
    Reads (J.image (fun r => ((d : ℚ) * r + v) / u))
      (fun X n => if P n then f X (φ n) else 0) := by
  obtain ⟨g, hg, eg⟩ := hf.affineOn hu hd v φ P he
  have eq : (fun X n => if P n then f X (φ n) else (0 : ℝ)) =
      (fun X n => (if P n then (1 : ℝ) else 0) * g X n) := by
    funext X n
    by_cases hn : P n
    · simp only [ite_eq_left hn, eg X n hn, one_mul]
    · simp only [ite_eq_right hn, zero_mul]
  rw [eq]
  exact (hP.mono (Finset.empty_subset _)).mul hg

theorem dvd {d : ℕ} (hd : 0 < d) :
    Reads J (fun _ n => if d ∣ n then 1 else 0) := by
  simpa only [Nat.dvd_iff_mod_eq_zero] using
    (Reads.residue (J := J) d hd (fun r => if r = 0 then 1 else 0))

theorem shift (hf : Reads J f) (i : ℕ) :
    Reads (J.image (fun r => r + i)) (fun X n => f X (n + i)) := by
  simpa using hf.affine (u := 1) (d := 1) Nat.one_pos Nat.one_pos i
    (fun n => n + i) (fun _ => True) (by intros; simp)
    (by simpa using Reads.const (J := ∅) 1)

theorem shiftSub (hf : Reads J f) (i : ℕ) :
    Reads (J.image (fun r => r - i)) (fun X n => if i ≤ n then f X (n - i) else 0) := by
  have hb : Reads ∅ (fun _ n => if i ≤ n then 1 else 0) := by
    have he : (fun _ : ℕ => fun n : ℕ => if i ≤ n then (1 : ℝ) else 0) =
        (fun X : ℕ => fun n : ℕ =>
          1 - (if (↑(1 : ℕ) : ℤ) * n ≤ (↑(0 : ℕ) : ℤ) * X + (i - 1 : ℤ)
            then (1 : ℝ) else 0)) := by
      funext X n
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add]
      split <;> split <;> simp <;> omega
    rw [he]
    exact (Reads.threshold 1 0 (i - 1 : ℤ)).map (fun x => 1 - x)
  simpa only [Nat.cast_one, Int.cast_neg, Int.cast_natCast, one_mul, div_one,
    ← sub_eq_add_neg] using hf.affine (u := 1) (d := 1) Nat.one_pos Nat.one_pos
      (-(i : ℤ)) (fun n => n - i) (fun n => i ≤ n) (by intros; simp; omega) hb

theorem dilate (hf : Reads J f) {d : ℕ} (hd : 0 < d) :
    Reads (J.image (fun r => r / d)) (fun X n => f X (d * n)) := by
  simpa using hf.affine hd (d := 1) Nat.one_pos 0
    (fun n => d * n) (fun _ => True) (by intros; simp)
    (by simpa using Reads.const (J := ∅) 1)

theorem divide (hf : Reads J f) {d : ℕ} (hd : 0 < d) :
    Reads (J.image (fun r => d * r)) (fun X n => if d ∣ n then f X (n / d) else 0) := by
  simpa using hf.affine (u := 1) Nat.one_pos hd 0
    (fun n => n / d) (fun n => d ∣ n) (by
      intro n hn
      simp only [Nat.cast_one, one_mul, add_zero, ← Int.natCast_mul, Nat.mul_div_cancel' hn])
    (Reads.dvd hd)

theorem swap (hf : Reads J f) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Reads (J.image (fun r => (p : ℚ) / q * r))
      (fun X n => if p ∣ n then f X (q * (n / p)) else 0) := by
  simpa only [Finset.image_image, Function.comp_def, div_eq_mul_inv, mul_assoc,
    mul_comm ((q : ℚ)⁻¹)] using (hf.dilate hq).divide hp

end Reads

end Chowla.Law
