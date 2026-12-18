/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Finite
public import LeanPool.OrdinaryChowla.Entropy.Variance
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting the output words of a selected set

A public value and one letter for each retained row suffice to specify the
entire output word. This bound does not depend on the number of samples.
-/

@[expose] public section
noncomputable section

/-! ## Selecting a small set of conditional row messages

The public labels form a finite type B. A table p b i gives the joint masses
of labels and samples. It is allowed to have null fibres. The alphabet of
each row can depend on its public label. The final decoder uses only that
label and the messages indexed by a single retained set.
-/

section

open Finset
namespace Chowla.Entropy

section Conditioning

variable {Ω R R' M : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq R']
  [Fintype M] [DecidableEq M]
  {p : Ω → ℝ} {G : Ω → R} {G' : Ω → R'} {a z : Ω → ℝ} {A : Ω → M}

/-- Conditional mean as a decoder on the full label alphabet. The value
is zero if the label has zero mass, including unattained labels. -/
def meanAt (p : Ω → ℝ) (G : Ω → R) (a : Ω → ℝ) (r : R) : ℝ :=
  (∑ i ∈ univ.filter (fun i => G i = r), p i * a i) /
    (∑ i ∈ univ.filter (fun i => G i = r), p i)

theorem meanAt_apply (i : Ω) : meanAt p G a (G i) = cond p G a i := rfl

theorem meanAt_abs_le_one (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, |a i| ≤ 1) (r : R) :
    |meanAt p G a r| ≤ 1 := by
  by_cases h : ∃ i, G i = r
  · obtain ⟨i, rfl⟩ := h
    exact cond_abs_le_one hp ha i
  · have hem : univ.filter (fun i => G i = r) = ∅ := by
      ext i
      simp [show G i ≠ r from fun hi => h ⟨i, hi⟩]
    simp [meanAt, hem]

omit [Fintype M] in
/-- Replace a centered message by the change in its conditional mean,
then use Pinsker on that message. The test z is visible after refinement. -/
theorem covariance_le_drop [Finite M] {f : M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) (hf : ∀ m, |f m| ≤ 1)
    (hz : ∀ i j, G' i = G' j → z i = z j) (hz' : ∀ i, |z i| ≤ 2) (t : ℝ) :
    2 * t * (∑ i, p i * ((f ∘ A) i - cond p G (f ∘ A) i) * z i) ≤
      4 * t ^ 2 * (∑ i, p i) + 2 * (ent p G A - ent p G' A) := by
  let _ := Fintype.ofFinite M
  let a := f ∘ A
  have hproj : (∑ i, p i * (a i - cond p G a i) * z i) =
      ∑ i, p i * (cond p G' a i - cond p G a i) * z i := by
    simp only [mul_sub, sub_mul, sum_sub_distrib]
    rw [sum_mul_cond (a := a) hp hz]
  rw [hproj]
  refine le_trans ?_ (add_le_add le_rfl (cond_sq_le_ent_sub (A := A) hp href hf))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have his : (z i) ^ 2 ≤ 2 ^ 2 :=
    by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hz' i) 2
  have h1 := mul_le_mul_of_nonneg_left his (mul_nonneg (hp i) (sq_nonneg t))
  have h2 := mul_nonneg (hp i) (sq_nonneg ((cond p G' a i - cond p G a i) - t * z i))
  unfold a at *
  linarith only [h1, h2]

end Conditioning

section Labels

variable {D Ω : Type*} {M : D → Type*}

/-- The retained messages, indexed by the actual finite set of retained rows. -/
def selected (A : ∀ d, Ω → M d) (S : Finset D) (i : Ω) (d : S) : M d := A d i

theorem selected_refines [DecidableEq D] (A : ∀ d, Ω → M d) (S : Finset D) (e : D) :
    ∀ i j, selected A (insert e S) i = selected A (insert e S) j →
      selected A S i = selected A S j := by
  intro i j h
  funext d
  exact congrFun h ⟨d, mem_insert_of_mem d.property⟩

theorem selected_insert_eq [DecidableEq D] (A : ∀ d, Ω → M d) (S : Finset D) (e : D)
    (i j : Ω) (h : selected A (insert e S) i = selected A (insert e S) j) :
    A e i = A e j :=
  congrFun h ⟨e, mem_insert_self _ _⟩

end Labels

section Selection

variable {B D Ω V : Type*} [Fintype B] [Fintype D] [Fintype Ω] [Fintype V]
  [DecidableEq D] {M : B → D → Type*}
  [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]

/-- Weighted information budget. The public label probability is already
included in p, so it appears exactly once. -/
def charge (p : B → Ω → ℝ) (μ : B → D → ℝ) (c : D → ℝ) (θ : ℝ) : ℝ :=
  (∑ b, (∑ i, p b i) * ∑ d, μ b d * c d) / θ

/-- Conditional entropy of one message at fixed public data, multiplied
by the mass of that public label. -/
def rowEnt (p : B → Ω → ℝ) (A : ∀ b d, Ω → M b d) (S : Finset D) (b : B) (d : D) : ℝ :=
  ent (p b) (selected (A b) S) (A b d)

/-- Weighted sum of row entropies after revealing the selected messages. -/
def potential (p : B → Ω → ℝ) (μ : B → D → ℝ) (A : ∀ b d, Ω → M b d)
    (S : Finset D) : ℝ :=
  ∑ b, ∑ d, μ b d * rowEnt p A S b d

/-- Conditional information between two rows at a fixed public label. -/
def rowInfo (p : B → Ω → ℝ) (A : ∀ b d, Ω → M b d) (S : Finset D)
    (b : B) (d e : D) : ℝ :=
  rowEnt p A S b d - rowEnt p A (insert e S) b d

variable {p : B → Ω → ℝ} {μ : B → D → ℝ}
  {A : ∀ b d, Ω → M b d} {c : D → ℝ} {β θ : ℝ}

omit [Fintype B] [Fintype D] [∀ b d, Fintype (M b d)] in
theorem rowInfo_nonneg [∀ b d, Finite (M b d)] (hp : ∀ b i, 0 ≤ p b i)
    (A : ∀ b d, Ω → M b d)
    (S : Finset D) (b : B) (d e : D) : 0 ≤ rowInfo p A S b d e :=
  sub_nonneg.mpr (ent_le_of_refines (hp b) (selected_refines (A b) S e))

omit [∀ b d, Fintype (M b d)] in
theorem sum_rowInfo (p : B → Ω → ℝ) (μ : B → D → ℝ) (A : ∀ b d, Ω → M b d)
    (S : Finset D) :
    (∑ b, ∑ d, ∑ e, μ b d * rowInfo p A S b d e) =
      ∑ e, (potential p μ A S - potential p μ A (insert e S)) := by
  calc
    _ = ∑ b, ∑ e, ∑ d, μ b d * rowInfo p A S b d e := sum_congr rfl fun b _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      simp only [potential, rowInfo, mul_sub, sum_sub_distrib]

/-- The deterministic retained set. The public data are averaged inside the
potential before minimization. -/
theorem select_messages (hp : ∀ b i, 0 ≤ p b i) (hμ : ∀ b d, 0 ≤ μ b d)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ) (A : ∀ b d, Ω → M b d)
    (hcard : ∀ b d, Real.log (Fintype.card (M b d)) ≤ c d) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∑ b, ∑ d, ∑ e, μ b d * rowInfo p A S b d e) ≤ charge p μ c θ := by
  have hn (S : Finset D) : 0 ≤ potential p μ A S :=
    sum_nonneg fun b _ => sum_nonneg fun d _ =>
      mul_nonneg (hμ b d) (ent_nonneg (hp b))
  have hbound : potential p μ A ∅ ≤ ∑ b, (∑ i, p b i) * ∑ d, μ b d * c d := by
    refine sum_le_sum fun b _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [mul_left_comm (∑ i, p b i)]
    exact mul_le_mul_of_nonneg_left
      ((ent_le_card (hp b)).trans
        (mul_le_mul_of_nonneg_left (hcard b d) (sum_nonneg fun i _ => hp b i))) (hμ b d)
  have hz (h : (∑ d, c d) = 0) : potential p μ A ∅ = 0 := by
    have hz' (d : D) := (sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).mp h d (mem_univ _)
    exact le_antisymm (by simpa only [hz', mul_zero, sum_const_zero] using hbound) (hn _)
  obtain ⟨S, hcost, hdrops⟩ := select_rows (potential p μ A) c hθ hc hn hz
  refine ⟨S, hcost, ?_⟩
  rw [sum_rowInfo, charge, le_div_iff₀ hθ, mul_comm]
  exact hdrops.trans hbound

/-- Original row readings. -/
def readRows (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (b : B) (v : V) (d : D) : Ω → ℝ :=
  f b v d ∘ A b d

/-- Conditional means of all readings given only the selected rows. -/
def projectRows (p : B → Ω → ℝ) (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (S : Finset D) (b : B) (v : V) (d : D) : Ω → ℝ :=
  cond (p b) (selected (A b) S) (readRows A f b v d)

/-- The decoder is defined even on tuples of retained messages that have
zero probability. It is a function of the public data and retained letters. -/
def decodeRows (p : B → Ω → ℝ) (w : B → V → D → ℝ) (A : ∀ b d, Ω → M b d)
    (f : ∀ b, V → ∀ d, M b d → ℝ) (S : Finset D)
    (b : B) (r : ∀ d : S, M b d) (v : V) : ℝ :=
  blend (w b v) fun d => meanAt (p b) (selected (A b) S) (readRows A f b v d) r

variable {w : B → V → D → ℝ} {f : ∀ b, V → ∀ d, M b d → ℝ}

omit [Fintype B] [Fintype V] [DecidableEq D] [∀ b d, Fintype (M b d)] in
theorem decodeRows_abs_le_one (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (A : ∀ b d, Ω → M b d) (hf : ∀ b v d x, |f b v d x| ≤ 1)
    (S : Finset D) (b : B) (r : ∀ d : S, M b d) (v : V) :
    |decodeRows p w A f S b r v| ≤ 1 :=
  abs_blend_le_one (hw b v) fun d =>
    meanAt_abs_le_one (hp b) (fun i => hf b v d (A b d i)) r

omit [Fintype B] [Fintype V] [Fintype D] [DecidableEq D] [∀ b d, Fintype (M b d)] in
theorem abs_residual_le (hp : ∀ b i, 0 ≤ p b i) (A : ∀ b d, Ω → M b d)
    (hf : ∀ b v d x, |f b v d x| ≤ 1) (S : Finset D) (b : B) (v : V) (d : D) (i : Ω) :
    |readRows A f b v d i - projectRows p A f S b v d i| ≤ 2 := by
  have h (j : Ω) : |readRows A f b v d j| ≤ 1 := hf b v d _
  refine (abs_sub _ _).trans ?_
  have hc : |projectRows p A f S b v d i| ≤ 1 := cond_abs_le_one (hp b) h i
  linarith only [h i, hc]

omit [Fintype B] [Fintype D] [Fintype V] [∀ b d, Fintype (M b d)] in
theorem row_covariance [∀ b d, Finite (M b d)] (hp : ∀ b i, 0 ≤ p b i)
    (A : ∀ b d, Ω → M b d)
    (hf : ∀ b v d x, |f b v d x| ≤ 1) (S : Finset D) (b : B) (d e : D) (v : V) (t : ℝ) :
    2 * t * (∑ i, p b i * (readRows A f b v d i - projectRows p A f S b v d i) *
                           (readRows A f b v e i - projectRows p A f S b v e i)) ≤
      4 * t ^ 2 * (∑ i, p b i) + 2 * rowInfo p A S b d e := by
  refine covariance_le_drop (A := A b d) (hp b) (selected_refines (A b) S e)
    (hf b v d) ?_ (abs_residual_le hp A hf S b v e) t
  intro i j h
  refine congrArg₂ (· - ·) ?_ (cond_eq_of_eq (selected_refines (A b) S e i j h))
  exact congrArg (f b v e) (selected_insert_eq (A b) S e i j h)

/-- Decoder evaluated at the actual retained messages. -/
def decoded (p : B → Ω → ℝ) (w : B → V → D → ℝ) (A : ∀ b d, Ω → M b d)
    (f : ∀ b, V → ∀ d, M b d → ℝ) (S : Finset D) (b : B) (v : V) (i : Ω) : ℝ :=
  decodeRows p w A f S b (selected (A b) S i) v

omit [DecidableEq D] in
/-- Lemma 10 with arbitrary upper bounds for the off-diagonal overlaps.
The same decoder works simultaneously for every target. -/
theorem contraction_with_overlap_bound
    (p : B → Ω → ℝ) (w : B → V → D → ℝ) (μ : B → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (c : D → ℝ) (θ β : ℝ)
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d) (hmass : totalWeight p w ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v e, post (w b v) e ≤ β)
    (hμ : ∀ b d, 0 ≤ μ b d)
    (hover : ∀ b d e, d ≠ e → (∑ v, w b v d * post (w b v) e) ≤ μ b d)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ)
    (hcard : ∀ b d, Real.log (Fintype.card (M b d)) ≤ c d)
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∀ b r v, |decodeRows p w A f S b r v| ≤ 1) ∧
      ∀ x : B → V → Ω → ℝ, √(mse p w x (decoded p w A f S)) ≤
        √(rowMse p w x (readRows A f)) + 2*√β + √(√(8 * charge p μ c θ)) := by
  classical
  obtain ⟨S, hcost, hJ⟩ := select_messages hp hμ hc hθ A hcard
  refine ⟨S, hcost, decodeRows_abs_le_one hp hw A hf S, fun x => ?_⟩
  exact contraction_of_pairs (x := x) (a := readRows A f) (c := projectRows p A f S)
    hp hw hmass hb hβ hμ hover (rowInfo_nonneg hp A S) hJ
    (abs_residual_le hp A hf S) (fun b d e _ v t _ => row_covariance hp A hf S b d e v t)

/-- Maximum overlap with a different row, with the maximum over no rows
defined as zero. -/
def overlap (w : B → V → D → ℝ) (b : B) (d : D) : ℝ :=
  if h : (univ.erase d).Nonempty then
    (univ.erase d).sup' h (fun e => ∑ v, w b v d * post (w b v) e)
  else 0

omit [Fintype B] in
theorem overlap_nonneg (hw : ∀ b v d, 0 ≤ w b v d) (b : B) (d : D) :
    0 ≤ overlap w b d := by
  unfold overlap
  split
  · rename_i h
    exact le_sup'_of_le _ h.choose_spec
      (sum_nonneg fun v _ => mul_nonneg (hw b v d) (post_nonneg (hw b v) _))
  · exact le_rfl

omit [Fintype B] in
theorem le_overlap (w : B → V → D → ℝ) (b : B) (d e : D) (h : d ≠ e) :
    (∑ v, w b v d * post (w b v) e) ≤ overlap w b d := by
  have he : e ∈ (univ.erase d) := mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩
  unfold overlap
  rw [dite_eq_left (show (univ.erase d).Nonempty from ⟨e, he⟩)]
  exact le_sup' (fun e => ∑ v, w b v d * post (w b v) e) he

/-- Finite conditional row entropy contraction, Lemma 10. Public labels and
messages may be arbitrarily dependent. Only the total incidence mass is
normalized. The fourth root is written as two successive square roots. -/
theorem row_entropy_contraction
    (p : B → Ω → ℝ) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (c : D → ℝ) (θ β : ℝ)
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d) (hmass : totalWeight p w ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v e, post (w b v) e ≤ β)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∀ b r v, |decodeRows p w A f S b r v| ≤ 1) ∧
      ∀ x : B → V → Ω → ℝ, √(mse p w x (decoded p w A f S)) ≤
        √(rowMse p w x (readRows A f)) + 2*√β + √(√(8 * charge p (overlap w) c θ)) := by
  refine contraction_with_overlap_bound p w (overlap w) A f c θ β hp hw hmass hb hβ
    (overlap_nonneg hw) (le_overlap w) hc hθ ?_ hf
  intro b d
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (M b d))).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact hc d
  · exact (Real.log_le_iff_le_exp h).mpr (hcard b d)

end Selection
end Chowla.Entropy

end

open Finset
namespace Chowla.Entropy

variable {B D Ω V : Type*} [Fintype B] [Fintype D] [Fintype Ω] [Fintype V]
  [DecidableEq D] {M : B → D → Type*}
  [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]

/-- A record consists of a public label and the messages in S. -/
abbrev Record (M : B → D → Type*) (S : Finset D) := Σ b, ∀ d : S, M b d

omit [Fintype D] in
theorem record_card_le (M : B → D → Type*) [∀ b d, Fintype (M b d)]
    (c : D → ℝ) (S : Finset D)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d)) :
    (Fintype.card (Record M S) : ℝ) ≤ Fintype.card B * Real.exp (∑ d ∈ S, c d) := by
  classical
  unfold Record
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _b : B, Real.exp (∑ d ∈ S, c d) := by
      refine sum_le_sum fun b _ => ?_
      rw [Fintype.card_pi, Nat.cast_prod, Real.exp_sum]
      have he : (∏ d : S, Real.exp (c d)) = ∏ d ∈ S, Real.exp (c d) :=
        prod_attach S (fun d => Real.exp (c d))
      rw [← he]
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun d _ => hcard b d)
    _ = _ := by simp

/-- A deterministic finite dictionary for the output words. -/
def dictionary (p : B → Ω → ℝ) (w : B → V → D → ℝ) (A : ∀ b d, Ω → M b d)
    (f : ∀ b, V → ∀ d, M b d → ℝ) (S : Finset D) : Finset (V → ℝ) := by
  classical
  exact univ.image (fun r : Record M S => decodeRows p w A f S r.1 r.2)

variable {p : B → Ω → ℝ} {w : B → V → D → ℝ}
  {A : ∀ b d, Ω → M b d} {f : ∀ b, V → ∀ d, M b d → ℝ}

theorem decoded_mem_dictionary (p : B → Ω → ℝ) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (S : Finset D) (b : B) (i : Ω) :
    (fun v => decoded p w A f S b v i) ∈ dictionary p w A f S := by
  classical
  exact mem_image.mpr ⟨⟨b, selected (A b) S i⟩, mem_univ _, rfl⟩

theorem abs_le_one_of_mem_dictionary (hp : ∀ b i, 0 ≤ p b i)
    (hw : ∀ b v d, 0 ≤ w b v d) (hf : ∀ b v d x, |f b v d x| ≤ 1)
    {S : Finset D} {a : V → ℝ} (ha : a ∈ dictionary p w A f S) (v : V) : |a v| ≤ 1 := by
  classical
  obtain ⟨r, _, rfl⟩ := mem_image.mp ha
  exact decodeRows_abs_le_one hp hw A hf S r.1 r.2 v

theorem dictionary_card_le {c : D → ℝ} {θ : ℝ} {S : Finset D}
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hcost : (∑ d ∈ S, c d) ≤ θ * ∑ d, c d) :
    ((dictionary p w A f S).card : ℝ) ≤ Fintype.card B * Real.exp (θ * ∑ d, c d) := by
  classical
  have h : (dictionary p w A f S).card ≤ Fintype.card (Record M S) := by
    unfold dictionary
    exact card_image_le.trans_eq card_univ
  exact (Nat.cast_le.mpr h).trans ((record_card_le M c S hcard).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) (Nat.cast_nonneg _)))

end Chowla.Entropy
