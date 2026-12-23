/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.SharpExamples
public import LeanPool.RationalSlopeExponents.SampleCost
public import LeanPool.RationalSlopeExponents.EvalArithmetic

/-!
# Two interpolation passes per input variable

Evaluation nodes are signed integers avoiding the target. The point
t^b costs at most b+1 when t is an input. Thus evaluation of each row
of length O(b) has cost O(b²). Every use of interpolation costs a factor
two on recursive terms. Two passes suffice to cover degrees below b².
-/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Interpolation
open Slopes.Dilation Slopes.Strips
variable {A : Finset ℚ} {f : ℚ → ℚ} {b n c w d h : ℕ} {K : ℝ} {r : ℚ}

open Classical in
lemma nodes (r : ℚ) (b : ℕ) :
    ∃ u : Fin (b + b) → ℤ,
      Function.Injective (fun i ↦ (u i : ℚ)) ∧
      (∀ i, (u i : ℚ) ≠ r) ∧
      ∀ i, |u i| ≤ 2 ^ (2 * b) := by
  let f (i : Fin (b + b)) : ℤ := (i.val : ℤ) + 1
  have hp (i : Fin (b + b)) : 0 < (f i : ℚ) := by unfold f; positivity
  have hm (i : Fin (b + b)) : |f i| ≤ 2 ^ (2 * b) := by
    unfold f
    rw [abs_of_pos (by positivity)]
    have hh : i.val + 1 ≤ 2 ^ (2 * b) := by
      have ht := Nat.lt_two_pow_self (n := 2 * b)
      omega
    exact_mod_cast hh
  have hi : Function.Injective (fun i ↦ (f i : ℚ)) := by
    intro i j he
    change (f i : ℚ) = (f j : ℚ) at he
    have hh : f i = f j := by exact_mod_cast he
    unfold f at hh
    exact Fin.ext (by omega)
  by_cases h : r ≤ 0
  · exact ⟨f, hi, fun i ↦ ne_of_gt (lt_of_le_of_lt h (hp i)), hm⟩
  refine ⟨fun i ↦ -f i, ?_, ?_, ?_⟩
  · intro i j he
    apply hi
    simpa using he
  · intro i
    rw [Int.cast_neg]
    linarith [hp i]
  · intro i
    simpa using hm i

open Classical in
lemma node_good (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hr : Good A r (K ^ (b + 1))) {u : ℤ} (hu : |u| ≤ 2 ^ (2 * b)) :
    Good A ((u : ℚ) - r) (K ^ (15 * b + 15)) := by
  have ha := integer hA hk h1 hu
  have ht := mult hA hk (negone hA hk h1) hr
  rw [neg_one_mul] at ht
  rw [sub_eq_add_neg]
  exact Good.raise hk (by omega) (Dilation.add hA hk h1 ha ht)

open Classical in
lemma sample_cost (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hb : 0 < b) (hr : Good A r (K ^ (b + 1))) (hf : Low b f)
    (hx : ∀ u : ℤ, |u| ≤ 2 ^ (2 * b) → Good A (f u) (K ^ w)) :
    Good A (f r) (K ^ (2 * w + 210 * (b * b))) := by
  obtain ⟨u, hi, hn, hm⟩ := nodes r b
  have ht := interpolate hA hk h1 hb hf hi hn
    (fun i ↦ node_good hA hk h1 hr (hm i)) (fun i ↦ hx _ (hm i))
  exact Good.raise hk (by nlinarith) ht

open Classical in
lemma two_passes (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hb : 0 < b) (hr : Good A r K) (a : ℕ → ℚ)
    (hx : ∀ u v : ℤ, |u| ≤ 2 ^ (2 * b) → |v| ≤ 2 ^ (2 * b) →
      Good A (twoDigits a b u v) (K ^ w)) :
    Good A (poly r (b * b) a) (K ^ (4 * w + 630 * (b * b))) := by
  have hpow : Good A (r ^ b) (K ^ (b + 1)) := by
    apply bound_power r b [] A hA K hk h1
    intro s hs
    simpa [show s = r by simpa using hs] using hr
  have hr' : Good A r (K ^ (b + 1)) := hr.mono (le_self_pow₀ hk (by omega))
  have hf : Low b (fun u ↦ twoDigits a b u r) :=
    low_poly (fun j ↦ poly r b (fun i ↦ a (j * b + i))) hb
  rw [regroup, show 4 * w + 630 * (b * b) = 2 * (2 * w + 210 * (b * b)) + 210 * (b * b) by ring]
  apply sample_cost hA hk h1 hb hpow hf
  intro u hu
  have hg : Low b (fun v ↦ twoDigits a b u v) := by
    simp_rw [transpose]
    exact low_poly _ hb
  exact sample_cost hA hk h1 hb hr' hg (fun v hv ↦ hx u v hu hv)

open Classical in
/-- An explicit cost for polynomial evaluations with degree bound b and height h. -/
def charge (k b h : ℕ) := 256 * 4 ^ k * (h + (8 * k + 1) * (b * b))

open Classical in
lemma charge_next (k b h : ℕ) :
    4 * charge k b (h + 2 * b * (2 * b + 1)) + 630 * (b * b) ≤ charge (k + 1) b h := by
  unfold charge
  rw [pow_succ]
  have hp : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have hq : b ≤ b * b := by nlinarith
  have hv := Nat.mul_le_mul_left (4 ^ k) hq
  have hw := Nat.mul_le_mul_right (b * b) hp
  linarith

open Classical in
theorem bounded_eval {R : List ℚ} {x : ℚ} (he : Eval R d h x) (hb : 0 < b) (hd : d < b * b) :
    Bound R x (charge R.length b h) := by
  induction R generalizing h x with
  | nil =>
    rw [Eval] at he
    obtain ⟨a, ha, rfl⟩ := he
    intro A hA K hk h1 _
    apply Good.raise hk _ (integer hA hk h1 ha)
    simp only [charge, List.length_nil, pow_zero]
    nlinarith
  | cons r R ih =>
    obtain ⟨a, ha, rfl⟩ := expand_eval he hd
    intro A hA K hk h1 hg
    apply Good.raise hk (charge_next R.length b h)
    apply two_passes hA hk h1 hb (hg r (by simp)) a
    intro u v hu hv
    exact ih (specialize ha hu hv) A hA K hk h1
      (fun t ht ↦ hg t (List.mem_cons_of_mem r ht))

end Slopes.Interpolation
