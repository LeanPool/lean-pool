/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Reads

/-! # Exterior observations

The forbidden set is finite. Taking products and applying arbitrary maps to
finite collections of exterior observations therefore preserve omission of
that entire set. Affine pullback moves the forbidden sites along with the
sites that are read.
-/

@[expose] public section

namespace Chowla.Law

variable {J E E' : Finset ℚ} {f g : ℕ → ℕ → ℝ}

theorem Reads.exterior (hf : Reads J f) (hd : Disjoint J E) :
    Exterior E f := ⟨J, hd, hf⟩

theorem Reads.base (hf : Reads ∅ f) : Exterior E f :=
  hf.exterior (by simp)

theorem Reads.signNat (i : ℕ) (hi : (i : ℚ) ∈ J) :
    Reads J (fun _ n => L (n + i)) := by
  simpa only [Nat.cast_one, one_mul, ← Int.natCast_add, Int.toNat_natCast] using
    (Reads.sign (J := J) 1 i Nat.one_pos (by simpa using hi))

theorem Reads.restrict (hf : Reads J f) (a : ℕ) :
    Reads J (fun X n => if n ≤ a * X then f X n else 0) := by
  have h := (Reads.threshold (J := J) 1 a 0).mul hf
  simpa only [Nat.cast_one, one_mul, add_zero, ← Int.natCast_mul,
              Int.ofNat_le, ite_mul, zero_mul] using h

theorem Reads.restrictDvd (hf : Reads J f) {d : ℕ} (hd : 0 < d) :
    Reads J (fun X n => if d ∣ n then f X n else 0) := by
  simpa only [ite_mul, one_mul, zero_mul] using (Reads.dvd hd).mul hf

namespace Exterior

theorem mono (hf : Exterior E f) (he : E' ⊆ E) : Exterior E' f := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact hj.exterior (hJ.mono_right he)

theorem const (a : ℝ) : Exterior E (fun _ _ => a) :=
  (Reads.const a).base

theorem residue (q : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
    Exterior E (fun _ n => F (n % q)) :=
  (Reads.residue q hq F).base

theorem dvd {d : ℕ} (hd : 0 < d) :
    Exterior E (fun _ n => if d ∣ n then 1 else 0) :=
  (Reads.dvd hd).base

theorem threshold (a b : ℕ) (c : ℤ) :
    Exterior E (fun X n => if (a : ℤ) * n ≤ (b : ℤ) * X + c then 1 else 0) :=
  (Reads.threshold a b c).base

theorem sign (a : ℕ) (c : ℤ) (ha : 0 < a) (hc : (c : ℚ) / a ∉ E) :
    Exterior E (fun _ n => L (((a : ℤ) * n + c).toNat)) :=
  ⟨{(c : ℚ) / a}, Finset.disjoint_singleton_left.mpr hc, .sign a c ha (by simp)⟩

theorem signNat (i : ℕ) (hi : (i : ℚ) ∉ E) :
    Exterior E (fun _ n => L (n + i)) :=
  ⟨{(i : ℚ)}, Finset.disjoint_singleton_left.mpr hi, Reads.signNat i (by simp)⟩

theorem map (hf : Exterior E f) (F : ℝ → ℝ) :
    Exterior E (fun X n => F (f X n)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.map F).exterior hJ

theorem map₂ (hf : Exterior E f) (hg : Exterior E g) (F : ℝ → ℝ → ℝ) :
    Exterior E (fun X n => F (f X n) (g X n)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  obtain ⟨K, hK, hk⟩ := hg
  refine ⟨J ∪ K, Finset.disjoint_union_left.mpr ⟨hJ, hK⟩, ?_⟩
  exact (hj.mono Finset.subset_union_left).map₂ (hk.mono Finset.subset_union_right) F

theorem add (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n + g X n) := hf.map₂ hg (· + ·)

theorem sub (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n - g X n) := hf.map₂ hg (· - ·)

theorem mul (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n * g X n) := hf.map₂ hg (· * ·)

theorem div (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n / g X n) := hf.map₂ hg (· / ·)

theorem neg (hf : Exterior E f) : Exterior E (fun X n => -f X n) := hf.map (-·)

theorem abs (hf : Exterior E f) : Exterior E (fun X n => |f X n|) := hf.map (fun x => |x|)

theorem sq (hf : Exterior E f) : Exterior E (fun X n => (f X n) ^ 2) := hf.map (· ^ 2)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Exterior E (F i)) :
    Exterior E (fun X n => ∑ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Exterior.const (E := E) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Exterior E (F i)) :
    Exterior E (fun X n => ∏ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Exterior.const (E := E) 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).mul
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem restrict (hf : Exterior E f) (a : ℕ) :
    Exterior E (fun X n => if n ≤ a * X then f X n else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.restrict a).exterior hJ

theorem restrictDvd (hf : Exterior E f) {d : ℕ} (hd : 0 < d) :
    Exterior E (fun X n => if d ∣ n then f X n else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.restrictDvd hd).exterior hJ

theorem shift (hf : Exterior E f) (i : ℕ) :
    Exterior (E.image (fun r => r + i)) (fun X n => f X (n + i)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.shift i).exterior ((Finset.disjoint_image (fun _ _ => add_right_cancel)).mpr hJ)

theorem shiftSub (hf : Exterior E f) (i : ℕ) :
    Exterior (E.image (fun r => r - i)) (fun X n => if i ≤ n then f X (n - i) else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  have hinj : Function.Injective (fun r : ℚ => r - i) := by
    intro a b h
    simpa only [sub_eq_add_neg, add_left_inj] using h
  exact (hj.shiftSub i).exterior ((Finset.disjoint_image hinj).mpr hJ)

theorem dilate_image (hf : Exterior E f) {d : ℕ} (hd : 0 < d) :
    Exterior (E.image (fun r => r / d)) (fun X n => f X (d * n)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  have hinj : Function.Injective (fun r : ℚ => r / d) :=
    fun _ _ => (div_left_inj₀ (Nat.cast_ne_zero.mpr hd.ne')).mp
  exact (hj.dilate hd).exterior ((Finset.disjoint_image hinj).mpr hJ)

theorem divide_image (hf : Exterior E f) {d : ℕ} (hd : 0 < d) :
    Exterior (E.image (fun r => d * r)) (fun X n => if d ∣ n then f X (n / d) else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  have hinj : Function.Injective (fun r : ℚ => d * r) :=
    fun _ _ => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')
  exact (hj.divide hd).exterior ((Finset.disjoint_image hinj).mpr hJ)

theorem dilate (hf : Exterior {0} f) {d : ℕ} (hd : 0 < d) :
    Exterior {0} (fun X n => f X (d * n)) := by
  simpa using hf.dilate_image hd

theorem divide (hf : Exterior {0} f) {d : ℕ} (hd : 0 < d) :
    Exterior {0} (fun X n => if d ∣ n then f X (n / d) else 0) := by
  simpa using hf.divide_image hd

theorem swap (hf : Exterior {0} f) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Exterior {0} (fun X n => if p ∣ n then f X (q * (n / p)) else 0) :=
  (hf.dilate hq).divide hp

end Exterior

end Chowla.Law
