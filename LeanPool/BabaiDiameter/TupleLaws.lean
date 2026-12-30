/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.PrefixMixing
public import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Restriction of the uniformly relabelled field to the complement

A permutation of the complement extends by the identity on the prefix.
The uniform average is unchanged by this extension. The support condition
on a harmonic row lets us evaluate its form entirely on the complement.
-/

@[expose] public section

namespace BabaiDiameter

-- InvariantEntries.lean
section

namespace InvariantEntries
open Finset LowDegree MatrixTransfer _root_.BabaiDiameter.Complement

variable {V : Type*} [Fintype V] [DecidableEq V] {m i s : ℕ}

/-- The lift given by `⟨fun k => (z k).val, fun _ _ h => z.injective (Subtype.ext h)⟩`. -/
def lift (x : Tuple V i) (z : Fin s ↪ ↥(outside x)) : Tuple V s :=
  ⟨fun k => (z k).val, fun _ _ h => z.injective (Subtype.ext h)⟩

theorem invariant (M : Rows (Entry V m s)) (x : Tuple V i)
    (u : Equiv.Perm ↥(outside x)) (z t : Fin s ↪ ↥(outside x)) :
    relabel i (uniformWeight _) M
      (index x, lift x (onTuple s u z), lift x (onTuple s u t)) =
    relabel i (uniformWeight _) M (index x, lift x z, lift x t) := by
  let r := Equiv.refl {a : V // a ∉ outside x}
  let p := Equiv.Perm.subtypeCongr (p := fun a => a ∈ outside x) u r
  have hp (a : V) (ha : a ∈ (index x).val) : p a = a := by
    have hn : a ∉ outside x := by
      rw [index_val] at ha
      simpa only [outside, mem_compl, not_not] using ha
    exact Equiv.Perm.subtypeCongr.right_apply u r hn
  have hP : onLayer i p (index x) = index x := by
    apply Subtype.ext
    change (index x).val.map p.toEmbedding = (index x).val
    ext a
    rw [mem_map]
    constructor
    · rintro ⟨b, hb, h⟩
      change p b = a at h
      rw [hp b hb] at h
      exact h ▸ hb
    · exact fun ha => ⟨a, ha, hp a ha⟩
  have hT (v : Fin s ↪ ↥(outside x)) :
      onTuple s p (lift x v) = lift x (onTuple s u v) := by
    apply Function.Embedding.ext
    intro j
    exact Equiv.Perm.subtypeCongr.left_apply_subtype u r (v j)
  have he : onEntry i s p (index x, lift x z, lift x t) =
      (index x, lift x (onTuple s u z), lift x (onTuple s u t)) := by
    change (onLayer i p (index x), onTuple s p (lift x z), onTuple s p (lift x t)) = _
    rw [hP, hT, hT]
  rw [← he]
  exact uniform_invariant (onEntry i s) (onEntry_mul i s) _ p _

lemma supported_sum (x : Tuple V i) (v : (Fin s → V) → ℝ)
    (hv : PrefixMixing.harmonic prefixRow x v) (F : (Fin s → V) → ℝ)
    (hF : ∀ z, v z = 0 → F z = 0) :
    (∑ z, F z) = ∑ z : Fin s ↪ ↥(outside x), F (lift x z) := by
  classical
  let embed := fun z : Fin s ↪ ↥(outside x) => (lift x z : Fin s → V)
  have he : (∑ z ∈ univ.image embed, F z) =
      ∑ z : Fin s ↪ ↥(outside x), F (lift x z) := by
    rw [sum_image]
    intro a _ b _ h
    exact Function.Embedding.ext fun k => Subtype.ext (congrFun h k)
  rw [← he]
  symm
  apply sum_subset (subset_univ _)
  intro z _ hz
  apply hF
  apply hv.1
  intro h
  let w : Fin s ↪ ↥(outside x) :=
    ⟨fun k => ⟨z k, mem_outside.mpr (h.2 k)⟩, fun _ _ heq => h.1 (congrArg Subtype.val heq)⟩
  exact hz (mem_image.mpr ⟨w, mem_univ _, rfl⟩)

/-- Both indices of the quadratic form can be restricted to injective
tuples avoiding all entries of x. -/
theorem form_eq (Z : Rows (Entry V i s)) (x : Tuple V i) (v : (Fin s → V) → ℝ)
    (hv : PrefixMixing.harmonic prefixRow x v) :
    PrefixMixing.form (block Z (index x)) v =
      ∑ z : Fin s ↪ ↥(outside x), ∑ t : Fin s ↪ ↥(outside x),
        Z (index x, lift x z, lift x t) * (restrict x v z * restrict x v t) := by
  let F := fun z t => block Z (index x) z t * (v z * v t)
  have h₁ : ∀ z, v z = 0 → (∑ t, F z t) = 0 := by
    intro z hz
    simp [F, hz]
  have h₂ (z : Fin s → V) : ∀ t, v t = 0 → F z t = 0 := by
    intro t ht
    simp [F, ht]
  change (∑ z, ∑ t, F z t) = _
  rw [supported_sum x v hv _ h₁]
  apply sum_congr rfl
  intro z _
  rw [supported_sum x v hv _ (h₂ (lift x z))]
  apply sum_congr rfl
  intro t _
  unfold F block
  rw [dite_eq_left (lift x z).injective, dite_eq_left (lift x t).injective]
  rfl

end InvariantEntries

end

-- QuotientExpansion.lean
section

/-!
## From an entrywise expansion to the mean test estimate

The expansion is on the complement of the prefix. It uses ordinary
permutations, with no assumption about uniformity on conjugacy classes.
-/
open Finset LowDegree MatrixTransfer ConditionalMixing _root_.BabaiDiameter.Complement BoundaryDecay
namespace QuotientExpansion
noncomputable section
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] {i m s : ℕ}

/--
The data data used by `QuotientExpansion`, carrying `diag`, `diagonal`, `perm`, `mass`,
`nonneg`.
-/
structure Data (Ω : Type*) [Fintype Ω] (Z : Rows (Entry V i s)) (a : ℝ) where
  /-- The diagonal component of `Data`, of type `Tuple V i → ℝ`. -/
  diag : Tuple V i → ℝ
  diagonal : ∀ x, diag x ≤ a
  /--
  The permutation component of `Data`, of type `∀ x : Tuple V i, Ω → Equiv.Perm ↥(outside
  x)`.
  -/
  perm : ∀ x : Tuple V i, Ω → Equiv.Perm ↥(outside x)
  /-- The mass component of `Data`, of type `Tuple V i → Ω → ℝ`. -/
  mass : Tuple V i → Ω → ℝ
  nonneg : ∀ x j, 0 ≤ mass x j
  total : ∀ x, ∑ j, mass x j ≤ 1
  few : ∀ x j, mass x j ≠ 0 → 2 * (fixed (perm x j)).card ≤ Fintype.card V - i
  entries : ∀ x : Tuple V i, ∀ z t : Fin s ↪ ↥(outside x),
    Z (index x, InvariantEntries.lift x z, InvariantEntries.lift x t) =
      InvariantMixture.kernel (diag x) (mass x) (perm x) z t

/-- The uniform law in Z supplies invariance for free. -/
def toQuotients {a : ℝ} {M : Rows (Entry V m s)}
    (Q : Data Ω (relabel i (uniformWeight _) M) a) :
    Quotients Ω (relabel i (uniformWeight _) M) a where
  diag := Q.diag
  diagonal := Q.diagonal
  perm := Q.perm
  mass := Q.mass
  nonneg := Q.nonneg
  total := Q.total
  few := Q.few
  expansion x v hv := by
    rw [InvariantEntries.form_eq _ x v hv, ← Complement.sq_eq hv]
    simp only [Q.entries]
    apply InvariantMixture.average (Q.diag x) (Q.mass x) (Q.perm x) (restrict x v)
    intro h z t
    rw [← Q.entries, ← Q.entries, InvariantEntries.invariant]

end
end QuotientExpansion

end

-- WordBall.lean
section

/-! The word ball is a finite set of permutations. Different spellings of
the same group element are counted only once. -/
namespace WordBall
open Finset BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {W : ℕ}

/--
The existence condition `∃ l : List (Equiv.Perm V), (∀ a ∈ l, a ∈ S) ∧ l.length ≤ W ∧ l.prod
= g`.
-/
def spells (S : Finset (Equiv.Perm V)) (W : ℕ) (g : Equiv.Perm V) : Prop :=
  ∃ l : List (Equiv.Perm V), (∀ a ∈ l, a ∈ S) ∧ l.length ≤ W ∧ l.prod = g

/-- Permutations representable by signed words of length at most the given radius. -/
def ball (S : Finset (Equiv.Perm V)) (W : ℕ) : Finset (Equiv.Perm V) := by
  classical
  exact univ.filter (spells S W)

variable {S : Finset (Equiv.Perm V)} {a b : Equiv.Perm V}

@[simp] theorem mem_ball : a ∈ ball S W ↔ spells S W a := by
  classical
  simp [ball]

theorem one_mem (S : Finset (Equiv.Perm V)) (W : ℕ) : 1 ∈ ball S W :=
  mem_ball.mpr ⟨[], by simp⟩

instance (S : Finset (Equiv.Perm V)) (W : ℕ) : Nonempty ↥(ball S W) := ⟨⟨1, one_mem S W⟩⟩

theorem mul_mem {R : ℕ} (ha : a ∈ ball S W) (hb : b ∈ ball S R) :
    a * b ∈ ball S (W + R) := by
  obtain ⟨u, hu, hU, rfl⟩ := mem_ball.mp ha
  obtain ⟨v, hv, hV, rfl⟩ := mem_ball.mp hb
  refine mem_ball.mpr ⟨u ++ v, ?_, ?_, List.prod_append⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (hu c) (hv c)
  · rw [List.length_append]
    exact Nat.add_le_add hU hV

theorem inv_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) : a⁻¹ ∈ ball S W := by
  obtain ⟨u, hu, hU, rfl⟩ := mem_ball.mp ha
  refine mem_ball.mpr ⟨(u.reverse.map fun g => g⁻¹), ?_, by simpa, ?_⟩
  · intro c hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    exact hs g (hu g (List.mem_reverse.mp hg))
  · clear hu hU ha
    induction u with
    | nil => simp
    | cons x u ih =>
      rw [List.reverse_cons, List.map_append, List.prod_append, ih]
      simp

theorem quotient_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) (hb : b ∈ ball S W) :
    b⁻¹ * a ∈ ball S (2 * W) := by
  rw [two_mul]
  exact mul_mem (inv_mem hs hb) ha

/-- No nonidentity element of the doubled ball moves at most 51 percent
of the labels. All comparisons here are exact integer inequalities. -/
def NoSmall (S : Finset (Equiv.Perm V)) (W : ℕ) : Prop :=
  ∀ g ∈ ball S (2 * W), g ≠ 1 →
    51 * Fintype.card V < 100 * (univ.filter (fun v => g v ≠ v)).card

theorem fixed_lt (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (a b : ↥(ball S W)) (hne : a ≠ b) :
    100 * (fixed (b.val⁻¹ * a.val)).card < 49 * Fintype.card V := by
  have hd : b.val⁻¹ * a.val ≠ 1 := by
    intro he
    exact hne (Subtype.ext (inv_mul_eq_one.mp he).symm)
  have hp := h _ (quotient_mem hs a.property b.property) hd
  have he := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => (b.val⁻¹ * a.val) v = v)
  rw [card_univ] at he
  change 51 * Fintype.card V <
    100 * (univ.filter (fun v => ¬ (b.val⁻¹ * a.val) v = v)).card at hp
  unfold fixed
  omega

end
end WordBall

end

-- RestrictedQuotient.lean
section

/-!
# Quotients on the complement of a prefix

If a and b agree on the entries of hx, the permutation h⁻¹ b⁻¹ a h
fixes x pointwise. Its restriction to the remaining points encodes the
equality of the two output suffixes.
-/

namespace RestrictedQuotient
open Finset LowDegree _root_.BabaiDiameter.Complement BoundaryDecay

variable {V : Type*} [Fintype V] [DecidableEq V] {i s : ℕ}

/-- The filtered set `univ.filter (fun v => a v = b v)` used by `RestrictedQuotient`. -/
def agreements (a b : Equiv.Perm V) := univ.filter (fun v => a v = b v)

theorem mem_agreements {a b : Equiv.Perm V} {v : V} :
    v ∈ agreements a b ↔ a v = b v := by simp [agreements]

/-- The ambient given by `h.trans (a.trans (b.symm.trans h.symm))`. -/
def ambient (h a b : Equiv.Perm V) : Equiv.Perm V :=
  h.trans (a.trans (b.symm.trans h.symm))

omit [Fintype V] [DecidableEq V] in
lemma ambient_eq (h a b : Equiv.Perm V) (v w : V) :
    ambient h a b v = w ↔ a (h v) = b (h w) := by
  change h.symm (b.symm (a (h v))) = w ↔ _
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]

lemma preserves (x : Tuple V i) (h a b : Equiv.Perm V)
    (hag : ∀ j, a (h (x j)) = b (h (x j))) (v : V) :
    v ∈ outside x ↔ ambient h a b v ∈ outside x := by
  have hf (j : Fin i) : ambient h a b (x j) = x j := (ambient_eq _ _ _ _ _).mpr (hag j)
  rw [mem_outside, mem_outside]
  constructor
  · intro hv j hEq
    exact hv j ((ambient h a b).injective (hEq.trans (hf j).symm))
  · intro hv j hEq
    exact hv j ((congrArg (ambient h a b) hEq).trans (hf j))

/-- The fallback value on pairs outside the agreement condition is the identity. -/
noncomputable def perm (x : Tuple V i) (h a b : Equiv.Perm V) : Equiv.Perm ↥(outside x) :=
  if hag : ∀ j, a (h (x j)) = b (h (x j)) then
    (ambient h a b).subtypeEquiv (preserves x h a b hag)
  else Equiv.refl _

theorem perm_eq (x : Tuple V i) (h a b : Equiv.Perm V)
    (hag : ∀ j, a (h (x j)) = b (h (x j))) (v w : ↥(outside x)) :
    perm x h a b v = w ↔ a (h v.val) = b (h w.val) := by
  rw [perm, dite_eq_left hag, ← ambient_eq h a b v.val w.val]
  exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩

theorem action (x : Tuple V i) (h a b : Equiv.Perm V)
    (hag : ∀ j, a (h (x j)) = b (h (x j))) (z t : Fin s ↪ ↥(outside x)) :
    onTuple s (perm x h a b) z = t ↔
      onTuple s a (onTuple s h (InvariantEntries.lift x z)) =
      onTuple s b (onTuple s h (InvariantEntries.lift x t)) := by
  constructor
  · intro he
    apply Function.Embedding.ext
    intro k
    apply (perm_eq x h a b hag (z k) (t k)).mp
    exact congrArg (fun y : Fin s ↪ ↥(outside x) => y k) he
  · intro he
    apply Function.Embedding.ext
    intro k
    apply (perm_eq x h a b hag (z k) (t k)).mpr
    exact congrArg (fun y : Tuple V s => y k) he

/-- Each fixed point of the restricted permutation is an agreement outside
the prescribed prefix. The i prefix positions account for all others. -/
theorem fixed_count (x : Tuple V i) (h a b : Equiv.Perm V)
    (hag : ∀ j, a (h (x j)) = b (h (x j))) :
    (fixed (perm x h a b)).card + i = (agreements a b).card := by
  let S := univ.image x
  let E := agreements (h.trans a) (h.trans b)
  have hc : S.card = i := by
    unfold S
    rw [card_image_of_injective _ x.injective, card_univ, Fintype.card_fin]
  have hsub : S ⊆ E := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact mem_agreements.mpr (hag j)
  have he : E.card = (agreements a b).card := by
    refine card_bij' (fun v _ => h v) (fun v _ => h.symm v) ?_ ?_
      (fun v _ => h.symm_apply_apply v) (fun v _ => h.apply_symm_apply v)
    · intro v hv
      exact mem_agreements.mpr ((mem_agreements (a := h.trans a) (b := h.trans b) (v := v)).mp hv)
    · intro v hv
      apply mem_agreements.mpr
      change a (h (h.symm v)) = b (h (h.symm v))
      rw [h.apply_symm_apply]
      exact mem_agreements.mp hv
  have hf : (fixed (perm x h a b)).card = (E \ S).card := by
    refine card_bij (fun v _ => v.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
    · intro v hv
      refine mem_sdiff.mpr ⟨?_, mem_compl.mp v.property⟩
      exact mem_agreements.mpr ((perm_eq x h a b hag v v).mp (mem_filter.mp hv).2)
    · intro v hv
      obtain ⟨he', hs⟩ := mem_sdiff.mp hv
      let w : ↥(outside x) := ⟨v, mem_compl.mpr hs⟩
      exact ⟨w, mem_filter.mpr ⟨mem_univ _, (perm_eq x h a b hag w w).mpr
        ((mem_agreements (a := h.trans a) (b := h.trans b) (v := v)).mp he')⟩, rfl⟩
  rw [hf, card_sdiff_of_subset hsub, ← hc, Nat.sub_add_cancel (card_le_card hsub), he]

end RestrictedQuotient

end

-- PairWeights.lean
section

/-!
# Weights in the quotient expansion

The raw weights sample two indices in the same restriction class. We
separate the equal-index pairs, since these contribute the identity on
every tuple. A class of zero mass contributes zero to both sums.
-/

namespace PairWeights
open Finset LowDegree
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    [Nonempty A] [Fintype L] [DecidableEq L] {i m : ℕ}

/-- The index given by `Equiv.Perm V × Layer V m × L × A × A`. -/
abbrev Idx (V A L : Type*) (m : ℕ) := Equiv.Perm V × Layer V m × L × A × A

/-- The numerical raw used in the pair weights estimate. -/
noncomputable def raw (label : Layer V m → A → L) (x : Tuple V i)
    (j : Idx V A L m) : ℝ :=
  let u := BallMixing.weights label (uniformWeight A)
  let (h, Q, l, b, c) := j
  ClassWalk.coeff i m (uniformWeight _) x h Q * (u Q l b * u Q l c / (∑ k, u Q l k))

/-- The sum over `j : Idx V A L m` of `if j.2.2.2.1 = j.2.2.2.2 then raw label x j else 0`. -/
noncomputable def diag (label : Layer V m → A → L) (x : Tuple V i) : ℝ :=
  ∑ j : Idx V A L m, if j.2.2.2.1 = j.2.2.2.2 then raw label x j else 0

/-- The mass given by `if j.2.2.2.1 = j.2.2.2.2 then 0 else raw label x j`. -/
noncomputable def mass (label : Layer V m → A → L) (x : Tuple V i)
    (j : Idx V A L m) : ℝ :=
  if j.2.2.2.1 = j.2.2.2.2 then 0 else raw label x j

omit [DecidableEq A] [Nonempty A] [Fintype L] in
theorem raw_nonneg (label : Layer V m → A → L) (x : Tuple V i)
    (j : Idx V A L m) : 0 ≤ raw label x j := by
  obtain ⟨h, Q, l, b, c⟩ := j
  have hu (d : A) : 0 ≤ BallMixing.weights label (uniformWeight A) Q l d := by
    unfold BallMixing.weights uniformWeight
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  exact mul_nonneg (ClassWalk.coeff_nonneg (uniformWeight _)
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) x h Q)
    (div_nonneg (mul_nonneg (hu b) (hu c)) (sum_nonneg fun k _ => hu k))

omit [Nonempty A] [Fintype L] in
theorem nonneg (label : Layer V m → A → L) (x : Tuple V i)
    (j : Idx V A L m) : 0 ≤ mass label x j := by
  unfold mass
  split
  · exact le_rfl
  · exact raw_nonneg label x j

omit [Nonempty A] in
theorem diag_nonneg (label : Layer V m → A → L) (x : Tuple V i) :
    0 ≤ diag label x := by
  refine sum_nonneg fun j _ => ?_
  split
  · exact raw_nonneg label x j
  · exact le_rfl

omit [DecidableEq A] in
theorem raw_sum (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (label : Layer V m → A → L) (x : Tuple V i) :
    ∑ j, raw label x j = 1 := by
  have hw (Q : Layer V m) :
      ∑ l, ∑ b, BallMixing.weights label (uniformWeight A) Q l b = 1 := by
    rw [sum_comm]
    simp only [BallMixing.weights, sum_ite_eq, mem_univ, ↓reduceIte, uniformWeight_sum]
  simp only [Fintype.sum_prod_type, raw, ← mul_sum, ClassField.class_mass, hw,
    mul_one, ClassWalk.coeff_sum hi hm, uniformWeight_sum]

theorem diag_add_mass (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (label : Layer V m → A → L) (x : Tuple V i) :
    diag label x + (∑ j, mass label x j) = 1 := by
  rw [diag, ← sum_add_distrib, ← raw_sum hi hm label x]
  apply sum_congr rfl
  intro j _
  unfold mass
  split <;> simp

theorem total (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (label : Layer V m → A → L) (x : Tuple V i) :
    ∑ j, mass label x j ≤ 1 := by
  rw [← diag_add_mass hi hm label x]
  exact le_add_of_nonneg_left (diag_nonneg label x)

omit [Nonempty A] in
theorem diagonal (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (label : Layer V m → A → L) (x : Tuple V i) :
    diag label x ≤ (Fintype.card L : ℝ) / Fintype.card A := by
  let r := (Fintype.card L : ℝ) / Fintype.card A
  have havg : (∑ h, ∑ Q, ClassWalk.coeff i m (uniformWeight _) x h Q * r) = r := by
    simp only [← sum_mul, ClassWalk.coeff_sum hi hm, uniformWeight_sum, one_mul]
  refine le_trans ?_ havg.le
  simp only [diag, Fintype.sum_prod_type, sum_ite_eq, mem_univ, ↓reduceIte, raw, ← mul_sum]
  refine sum_le_sum fun h _ => sum_le_sum fun Q _ => ?_
  apply mul_le_mul_of_nonneg_left _ (ClassWalk.coeff_nonneg (uniformWeight _)
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) x h Q)
  apply ClassField.diagonal_mass_le (BallMixing.weights label (uniformWeight A) Q)
  intro l b
  unfold BallMixing.weights uniformWeight
  split
  · exact Or.inr (one_div _).symm
  · exact Or.inl rfl

end PairWeights

end

-- PairKernel.lean
section

/-! Expand the uniformly relabelled class field using all choices of
(h,Q,l,b,c). The zero-weight cases do not require a conditional law. -/
open Finset LowDegree _root_.BabaiDiameter.Complement MatrixTransfer PairWeights
namespace PairKernel
noncomputable section
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [DecidableEq L] {i m s : ℕ}

/--
The hit given by `onTuple s (a j.2.2.2.1) (onTuple s j.1 z) = onTuple s (a j.2.2.2.2)
(onTuple s j.1 t)`.
-/
def hit (a : A → Equiv.Perm V) (z t : Tuple V s) (j : Idx V A L m) : Prop :=
  onTuple s (a j.2.2.2.1) (onTuple s j.1 z) =
    onTuple s (a j.2.2.2.2) (onTuple s j.1 t)

instance (a : A → Equiv.Perm V) (z t : Tuple V s) (j : Idx V A L m) :
    Decidable (hit a z t j) := by unfold hit; infer_instance

theorem support (a : A → Equiv.Perm V) (label : Layer V m → A → L)
    (ha : ∀ Q b c, label Q b = label Q c → ∀ v ∈ Q.val, a b v = a c v)
    (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) (l : L) (b c : A)
    (hne : raw label x (h, Q, l, b, c) ≠ 0) :
    ∀ j, a b (h (x j)) = a c (h (x j)) := by
  have hsub : (onLayer i h (index x)).val ⊆ Q.val := by
    by_contra hn
    simp [raw, ClassWalk.coeff, hn] at hne
  have hb : label Q b = l := by
    by_contra hn
    simp [raw, BallMixing.weights, hn] at hne
  have hc : label Q c = l := by
    by_contra hn
    simp [raw, BallMixing.weights, hn] at hne
  intro j
  apply ha Q b c (hb.trans hc.symm)
  apply hsub
  change h (x j) ∈ (index x).val.map h.toEmbedding
  rw [index_val]
  exact mem_map.mpr ⟨x j, mem_image_of_mem _ (mem_univ j), rfl⟩

variable [Fintype L]

/-- The field data in the pair kernel construction. -/
def field (s i : ℕ) (a : A → Equiv.Perm V) (label : Layer V m → A → L) :=
  relabel i (uniformWeight _) (ClassField.field s a (BallMixing.weights label (uniformWeight A)))

theorem expansion (a : A → Equiv.Perm V) (label : Layer V m → A → L)
    (x : Tuple V i) (z t : Tuple V s) :
    field s i a label (index x, z, t) =
      ∑ j : Idx V A L m, if hit a z t j then raw label x j else 0 := by
  let u := BallMixing.weights label (uniformWeight A)
  unfold field relabel
  rw [walk_apply, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  change uniformWeight _ h * (1 / ((Fintype.card V - i).choose (m-i) : ℝ) *
    ∑ Q : Layer V m, if (onLayer i h (index x)).val ⊆ Q.val then
      ClassField.field s a u (Q, onTuple s h z, onTuple s h t) else 0) = _
  rw [← mul_assoc, mul_one_div, mul_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro Q _
  by_cases hs : (onLayer i h (index x)).val ⊆ Q.val
  · rw [ite_eq_left hs, ClassField.field_apply]
    simp only [Fintype.sum_prod_type, hit, raw, ClassWalk.coeff, hs,↓reduceIte, mul_sum,
      mul_ite, mul_zero, u]
  · simp [hs, raw, ClassWalk.coeff]

end
end PairKernel

end

-- PairReduction.lean
section

/-! Match the positive-weight pairs to permutations on the complement.
Equal indices contribute a scalar times the identity. -/

open Finset LowDegree _root_.BabaiDiameter.Complement MatrixTransfer PairWeights InvariantEntries
namespace PairKernel
noncomputable section
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  [DecidableEq L] {i m s : ℕ}

/-- The quotient given by `RestrictedQuotient.perm x j.1 (a j.2.2.2.1) (a j.2.2.2.2)`. -/
def quotient (a : A → Equiv.Perm V) (x : Tuple V i) (j : Idx V A L m) :
    Equiv.Perm ↥(outside x) :=
  RestrictedQuotient.perm x j.1 (a j.2.2.2.1) (a j.2.2.2.2)

variable (a : A → Equiv.Perm V) (label : Layer V m → A → L)
    (ha : ∀ Q b c, label Q b = label Q c → ∀ v ∈ Q.val, a b v = a c v)

omit [Fintype A] [DecidableEq A] [DecidableEq L] in
lemma hit_self (x : Tuple V i) (z t : Fin s ↪ ↥(outside x))
    (h : Equiv.Perm V) (Q : Layer V m) (l : L) (b : A) :
    hit a (lift x z) (lift x t) (h, Q, l, b, b) ↔ z = t := by
  unfold hit
  rw [Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
  constructor
  · intro he
    exact Function.Embedding.ext fun j => Subtype.ext
      (congrArg (fun w : Tuple V s => w j) he)
  · exact congrArg (lift x)

include ha in
lemma term (x : Tuple V i) (z t : Fin s ↪ ↥(outside x)) (j : Idx V A L m) :
    (if hit a (lift x z) (lift x t) j then raw label x j else 0) =
    (if z = t then (if j.2.2.2.1 = j.2.2.2.2 then raw label x j else 0) else 0) +
    (if onTuple s (quotient a x j) z = t then mass label x j else 0) := by
  obtain ⟨h, Q, l, b, c⟩ := j
  by_cases he : b = c
  · subst c
    simp only [mass,↓reduceIte, hit_self, ite_self, add_zero]
  · by_cases hw : raw label x (h, Q, l, b, c) = 0
    · simp [mass, hw]
    · have hag := support a label ha x h Q l b c hw
      have hh : onTuple s (quotient a x (h, Q, l, b, c)) z = t ↔
          hit a (lift x z) (lift x t) (h, Q, l, b, c) :=
        RestrictedQuotient.action x h (a b) (a c) hag z t
      simp only [mass, he,↓reduceIte, ite_self, zero_add, hh]

include ha in
theorem fixed_card (x : Tuple V i) (j : Idx V A L m) (hj : mass label x j ≠ 0) :
    (BoundaryDecay.fixed (quotient a x j)).card + i =
      (RestrictedQuotient.agreements (a j.2.2.2.1) (a j.2.2.2.2)).card := by
  obtain ⟨h, Q, l, b, c⟩ := j
  have hr : raw label x (h, Q, l, b, c) ≠ 0 := by
    intro he
    simp [mass, he] at hj
  exact RestrictedQuotient.fixed_count x h (a b) (a c) (support a label ha x h Q l b c hr)

variable [Fintype L]
include ha in
theorem entries (x : Tuple V i) (z t : Fin s ↪ ↥(outside x)) :
    field s i a label (index x, lift x z, lift x t) =
      InvariantMixture.kernel (PairWeights.diag label x) (mass label x) (quotient a x) z t := by
  rw [expansion]
  simp only [term a label ha, sum_add_distrib, InvariantMixture.kernel]
  by_cases he : z = t <;> simp [he, PairWeights.diag]

end
end PairKernel

end

-- WordLabels.lean
section

/-! ## Canonical restriction classes for a symmetric word ball -/

open Finset LowDegree BoundaryDecay RestrictedQuotient
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W m : ℕ}

/--
The enumerate given by `Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe,
Q.property])`.
-/
def enumerate (Q : Layer V m) : Fin m ≃ ↥Q.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, Q.property])

/-- The restriction of a permutation is an ordered sample of m distinct labels. -/
def label (Q : Layer V m) (a : ↥(ball S W)) : Tuple V m where
  toFun k := a.val (enumerate Q k).val
  inj' _ _ h := (enumerate Q).injective (Subtype.ext (a.val.injective h))

theorem label_iff (Q : Layer V m) (a b : ↥(ball S W)) :
    label Q a = label Q b ↔ ∀ v ∈ Q.val, a.val v = b.val v := by
  constructor
  · intro he v hv
    obtain ⟨k, hk⟩ := (enumerate Q).surjective ⟨v, hv⟩
    have hh : a.val (enumerate Q k).val = b.val (enumerate Q k).val :=
      congrArg (fun z : Tuple V m => z k) he
    rwa [hk] at hh
  · intro h
    exact Function.Embedding.ext fun k => h _ (enumerate Q k).property

theorem label_card (V : Type*) [Fintype V] (m : ℕ) :
    Fintype.card (Tuple V m) = (Fintype.card V).descFactorial m := by
  unfold Tuple
  rw [Fintype.card_embedding_eq, Fintype.card_fin]

theorem agreements_eq (a b : Equiv.Perm V) :
    agreements a b = fixed (b⁻¹ * a) := by
  ext v
  rw [mem_agreements, fixed, mem_filter, and_iff_right (mem_univ _)]
  change a v = b v ↔ b.symm (a v) = v
  exact (b.symm_apply_eq).symm

theorem agreements_lt (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (a b : ↥(ball S W)) (hne : a ≠ b) :
    100 * (agreements a.val b.val).card < 49 * Fintype.card V := by
  rw [agreements_eq]
  exact fixed_lt hs h a b hne

end
end WordBall

end

-- BallBounds.lean
section

/-!
# The identity weight and numerical estimates for the word ball

Here B is the size of the ball, T is log B / log n, and A stands for αD.
Thus ηD = 100000 A. The estimates distinguish the root mean square error
exp (−1000 A) from the threshold exp (−100 A) outside the exceptional set.
-/

namespace BallBounds

/-- The last inequality of (9), including the case m > n. -/
theorem identity_bound (n m B : ℕ) (hn : 1 < n) (hB : 0 < B) :
    (n.descFactorial m : ℝ) / B ≤
      (n : ℝ) ^ ((m : ℝ) - Real.log (B : ℝ) / Real.log (n : ℝ)) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by positivity
  have hlog := (Real.log_pos hn').ne'
  have he : (n : ℝ) ^ (Real.log (B : ℝ) / Real.log (n : ℝ)) = B := by
    rw [Real.rpow_def_of_pos hp, mul_div_cancel₀ _ hlog, Real.exp_log (by positivity)]
  rw [Real.rpow_sub hp, Real.rpow_natCast, he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.descFactorial_le_pow n m

/-- With m = J + ⌊ηD/2⌋, the gap T − m is at least ηD/2. -/
theorem gap_of_floor (D J : ℕ) (T η α : ℝ) (hη : 0 ≤ η)
    (hα : 100000 * α = η) (hD : D ≤ J) (hT : 0 ≤ T)
    (hJ : (J : ℝ) ≤ (1 - η) * T) :
    50000 * (α * D) ≤ T - ((J + ⌊η * D / 2⌋₊ : ℕ) : ℝ) := by
  have hd : (D : ℝ) ≤ J := by exact_mod_cast hD
  have ht : (D : ℝ) ≤ T := by nlinarith
  have hfloor := Nat.floor_le (show 0 ≤ η * (D : ℝ) / 2 by positivity)
  rw [Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left ht hη, congrArg (fun x : ℝ => x * D) hα]

/-- The gap and log n ≥ 1 make the identity term exponentially small. -/
theorem identity_gap (n m : ℕ) (T A : ℝ) (hlog : 1 ≤ Real.log (n : ℝ))
    (hA : 0 ≤ A) (hgap : 50000 * A ≤ T - m) :
    (n : ℝ) ^ ((m : ℝ) - T) ≤ Real.exp (-50000 * A) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; norm_num at hlog)
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hlog (show 0 ≤ T - m by linarith)]

/-- Both error terms fit in the difference between the two exponentials.
The larger threshold exp (−100 A) suffices for this step. -/
theorem theta_of_errors (s : ℕ) (A a δ : ℝ) (hA : 1 ≤ A) (hs : 1 ≤ s)
    (hsize : (s : ℝ) ≤ 2 * A) (ha : a ≤ Real.exp (-100 * A))
    (hδ : δ ≤ Real.exp (-100 * A)) :
    Real.exp (-(s : ℝ) / 8) + a + δ ≤ Real.exp (-(s : ℝ) / 10) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have he : 80 * Real.exp (-100 * A) ≤ Real.exp (-(s : ℝ) / 8) := calc
    _ ≤ Real.exp (100 * A - s / 8) * Real.exp (-100 * A) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact le_trans (by linarith) (Real.add_one_le_exp _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have ht : (1 + 1 / 40) * Real.exp (-(s : ℝ) / 8) ≤ Real.exp (-(s : ℝ) / 10) := calc
    _ ≤ Real.exp ((s : ℝ) / 40) * Real.exp (-(s : ℝ) / 8) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact le_trans (by linarith) (Real.add_one_le_exp _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  linarith

theorem theta_bound (n m s : ℕ) (T A : ℝ) (hlog : 1 ≤ Real.log (n : ℝ))
    (hgap : 50000 * A ≤ T - m) (hA : 1 ≤ A) (hs : 1 ≤ s)
    (hsize : (s : ℝ) ≤ 2 * A) {δ : ℝ} (hδ : δ ≤ Real.exp (-100 * A)) :
    Real.exp (-(s : ℝ) / 8) + (n : ℝ) ^ ((m : ℝ) - T) + δ ≤
      Real.exp (-(s : ℝ) / 10) := by
  apply theta_of_errors s A _ _ hA hs hsize _ hδ
  exact (identity_gap n m T A hlog (by linarith) hgap).trans
    (Real.exp_le_exp.mpr (by linarith))

/-- The rate hypothesis with the diagonal weight bounded by n^(m−T). -/
theorem rate_log_bound (n m s : ℕ) (T A : ℝ) (hlog : 1 ≤ Real.log (n : ℝ))
    (hgap : 50000 * A ≤ T - m)
    (hA : 1 ≤ A) (hs : 1 ≤ s) (hsize : (s : ℝ) ≤ 2 * A) :
    (n : ℝ) ^ ((m : ℝ) - T) + (4 / 5 : ℝ) ^ s + Real.exp (-100 * A) ≤
      Real.exp (-(s : ℝ) / 20) ^ 2 := by
  have hc : (4 / 5 : ℝ) ^ s ≤ Real.exp (-(s : ℝ) / 8) := by
    rw [show -(s : ℝ) / 8 = (s : ℝ) * (-1 / 8) by ring, Real.exp_natCast_mul]
    apply pow_le_pow_left₀ (by norm_num)
    exact le_trans (by norm_num) (Real.add_one_le_exp (-1 / 8))
  rw [sq, ← Real.exp_add, show -(s : ℝ) / 20 + -(s : ℝ) / 20 = -(s : ℝ) / 10 by ring]
  refine le_trans ?_ (theta_bound n m s _ A hlog hgap hA hs hsize le_rfl)
  rw [add_comm (Real.exp _)]
  exact add_le_add (add_le_add le_rfl hc) le_rfl

/-- The numerical rate hypothesis of BallMixing.mean_test with the
falling factorial diagonal bound and r = exp (−s/20). -/
theorem rate_bound (n m B s : ℕ) (A : ℝ) (hn : 1 < n) (hB : 0 < B)
    (hlog : 1 ≤ Real.log (n : ℝ))
    (hgap : 50000 * A ≤ Real.log (B : ℝ) / Real.log (n : ℝ) - m)
    (hA : 1 ≤ A) (hs : 1 ≤ s) (hsize : (s : ℝ) ≤ 2 * A) :
    (n.descFactorial m : ℝ) / B + (4 / 5 : ℝ) ^ s + Real.exp (-100 * A) ≤
      Real.exp (-(s : ℝ) / 20) ^ 2 := by
  refine le_trans ?_ (rate_log_bound n m s _ A hlog hgap hA hs hsize)
  exact add_le_add (add_le_add (identity_bound n m B hn hB) le_rfl) le_rfl

open LayerNorm

/-- The square of the second singular value bound is at most (3/4)^(m-i).
The exponent 32000 A is smaller than the paper's ηD/3. -/
theorem beta_bound (m i d : ℕ) (A : ℝ) (hm : 0 < m) (hd : m ≤ 4 * (d + 1))
    (hgap : 32000 * A ≤ ((m - i : ℕ) : ℝ)) :
    beta m i d ≤ Real.exp (-4000 * A) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd' : (m : ℝ) ≤ 4 * ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hfrac : (1 : ℝ) / 4 ≤ ((d + 1 : ℕ) : ℝ) / m := (le_div_iff₀ hp).mpr (by linarith)
  have hx : max (1 - ((d + 1 : ℕ) : ℝ) / m) 0 ≤ Real.exp (-1 / 4) :=
    max_le (le_trans (by linarith) (Real.add_one_le_exp _)) (Real.exp_pos _).le
  apply (sq_le_sq₀ (beta_nonneg _ _ _) (Real.exp_pos _).le).mp
  rw [beta_sq]
  refine le_trans (pow_le_pow_left₀ (le_max_right _ _) hx (m-i)) ?_
  rw [← Real.exp_natCast_mul, sq, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The direct L² estimate before removing exceptional prefixes. -/
theorem error_sq (n m i D s : ℕ) (A : ℝ) (hn : 0 < n)
    (hA : 1 ≤ A) (hD : 1000 * A ≤ D) (hm : 0 < m)
    (hd : m ≤ 4 * (D - 2 * s + 1))
    (hgap : 32000 * A ≤ ((m - i : ℕ) : ℝ))
    (hsize : (s : ℝ) * Real.log n ≤ 2 * A) :
    (max (2 * Real.exp (-10 * D)) (beta m i (D - 2 * s))) ^ 2 * (n : ℝ) ^ s ≤
      Real.exp (-1000 * A) ^ 2 := by
  have hξ : 2 * Real.exp (-10 * D) ≤ Real.exp (-4000 * A) := calc
    _ ≤ Real.exp 1 * Real.exp (-10 * D) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact le_trans (by norm_num) (Real.add_one_le_exp (1 : ℝ))
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
  have hx := max_le hξ (beta_bound m i _ A hm hd hgap)
  have he : (n : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log n) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (le_trans (beta_nonneg _ _ _) (le_max_right _ _)) hx 2) (by positivity)).trans ?_
  rw [he, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The numerical exceptional-set hypothesis of BallMixing.mean_test for
p = δ = exp (−100 A). -/
theorem num_bound (n m i D s : ℕ) (A : ℝ) (hn : 0 < n)
    (hA : 1 ≤ A) (hD : 1000 * A ≤ D) (hm : 0 < m)
    (hd : m ≤ 4 * (D - 2 * s + 1))
    (hgap : 32000 * A ≤ ((m - i : ℕ) : ℝ))
    (hsize : (s : ℝ) * Real.log n ≤ 2 * A) :
    (max (2 * Real.exp (-10 * D)) (beta m i (D - 2 * s))) ^ 2 * (n : ℝ) ^ s ≤
      Real.exp (-100 * A) * Real.exp (-100 * A) ^ 2 := by
  refine (error_sq n m i D s A hn hA hD hm hd hgap hsize).trans ?_
  rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Equation (14), written with r^q and the square root as in the conclusion
of BallMixing.mean_test. Here q satisfies the two ceiling bounds. -/
theorem walk_bound (n s q : ℕ) (A : ℝ) (hn : 0 < n)
    (hlog : 1 ≤ Real.log (n : ℝ)) (hA : 100 * Real.log n ≤ A)
    (hs : A ≤ 2 * (s : ℝ) * Real.log n)
    (hq : 100000 * Real.log n ≤ (q : ℝ)) (hq' : (q : ℝ) ≤ 100000 * Real.log n + 1) :
    (q : ℝ) * Real.exp (-100 * A) +
      Real.exp (-(s : ℝ) / 20) ^ q * Real.sqrt ((n : ℝ) ^ s) ≤ Real.exp (-50 * A) := by
  have hroot : Real.sqrt ((n : ℝ) ^ s) = Real.exp ((s : ℝ) * Real.log n / 2) := by
    have he : (n : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log n / 2) ^ 2 := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_natCast_mul, Real.exp_log (by positivity)]
    rw [he, Real.sqrt_sq (Real.exp_pos _).le]
  have hw : Real.exp (-(s : ℝ) / 20) ^ q * Real.sqrt ((n : ℝ) ^ s) ≤
      Real.exp (-100 * A) := by
    rw [hroot, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ (s : ℝ) by positivity)]
  have hq1 : (q : ℝ) + 1 ≤ Real.exp (50 * A) := calc
    _ ≤ (25 * A + 1) ^ 2 := by
      nlinarith [show 0 ≤ A * (A - 100) from mul_nonneg (by linarith) (by linarith)]
    _ ≤ Real.exp (25 * A) ^ 2 := by
      exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (q + 1 : ℝ) * Real.exp (-100 * A) := by rw [add_mul, one_mul]; exact add_le_add le_rfl hw
    _ ≤ Real.exp (50 * A) * Real.exp (-100 * A) :=
      mul_le_mul_of_nonneg_right hq1 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- All three numerical bounds with the floors and ceiling used in the
proof. The two upper bounds on J give the gaps for the diagonal and
the layer estimates separately. -/
theorem paper_bounds (n m i D J s q B : ℕ) (η α : ℝ)
    (hn : 1 < n) (hB : 0 < B) (hlog : 1 ≤ Real.log (n : ℝ))
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hα : 100000 * α = η)
    (hD : 100 * Real.log n ≤ α * D) (hJ : D ≤ J)
    (hJ₁ : (J : ℝ) ≤ (1 + α / 1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - η) * (Real.log B / Real.log n))
    (hm : m = J + ⌊η * D / 2⌋₊) (hi : i ≤ J)
    (hs : ⌊α * D / Real.log n⌋₊ ≤ s) (hs' : s ≤ 2 * ⌊α * D / Real.log n⌋₊)
    (hq : q = ⌈100000 * Real.log n⌉₊) :
    let A := α * D
    ((n.descFactorial m : ℝ) / B + (4 / 5 : ℝ) ^ s + Real.exp (-100 * A) ≤
      Real.exp (-(s : ℝ) / 20) ^ 2) ∧
    ((max (2 * Real.exp (-10 * D)) (beta m i (D - 2 * s))) ^ 2 * (n : ℝ) ^ s ≤
      Real.exp (-100 * A) * Real.exp (-100 * A) ^ 2) ∧
    ((q : ℝ) * Real.exp (-100 * A) +
      Real.exp (-(s : ℝ) / 20) ^ q * Real.sqrt ((n : ℝ) ^ s) ≤ Real.exp (-50 * A)) := by
  let A := α * D
  let L := Real.log (n : ℝ)
  let t := ⌊A / L⌋₊
  have hL : 0 < L := by unfold L; linarith only [hlog]
  have hA : 1 ≤ A := by unfold A; linarith only [hD, hlog]
  have hAL : 100 * L ≤ A := hD
  have hηD : η * D = 100000 * A := by rw [← hα]; unfold A; ring
  have hAD : 100000 * A ≤ D := by
    rw [← hηD]
    exact mul_le_of_le_one_left (by positivity) hη'
  have hts : (t : ℝ) ≤ s := by exact_mod_cast (show t ≤ s from hs)
  have hst : (s : ℝ) ≤ 2 * t := by exact_mod_cast (show s ≤ 2 * t from hs')
  have ht₁ : (t : ℝ) * L ≤ A := (le_div_iff₀ hL).mp
    (Nat.floor_le (div_nonneg (by linarith only [hA]) hL.le))
  have ht₂ : A < (t + 1 : ℝ) * L := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
  have hlow : A ≤ 2 * (s : ℝ) * L := by
    linarith only [ht₂, hAL, hL, mul_le_mul_of_nonneg_right hts hL.le]
  have hupp : (s : ℝ) * L ≤ 2 * A := by
    linarith only [ht₁, mul_le_mul_of_nonneg_right hst hL.le]
  have hs₁ : 1 ≤ s := Nat.pos_of_ne_zero (by
    intro he
    rw [he, Nat.cast_zero, mul_zero, zero_mul] at hlow
    linarith only [hlow, hA])
  have hs₂ : (s : ℝ) ≤ 2 * A :=
    (le_mul_of_one_le_right (by positivity) hlog).trans hupp
  have hT : 0 ≤ Real.log B / Real.log n :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hB)) hL.le
  have hgap := gap_of_floor D J _ η α hη hα hJ hT hJ₂
  rw [← hm] at hgap
  refine ⟨rate_bound n m B s A hn hB hlog hgap hA hs₁ hs₂, ?_, ?_⟩
  · have hmi : 32000 * A ≤ ((m-i : ℕ) : ℝ) := by
      have hi' : (i : ℝ) ≤ J := by exact_mod_cast hi
      rw [Nat.cast_sub (by omega : i ≤ m), hm, Nat.cast_add]
      linarith only [Nat.lt_floor_add_one (η * D / 2), hηD, hA, hi']
    have hmd : m ≤ 2 * D := by
      have hu : (m : ℝ) ≤ 2 * D := by
        rw [hm, Nat.cast_add]
        have hf := Nat.floor_le (show 0 ≤ η * D / 2 by positivity)
        change 100000 * (α * D) ≤ D at hAD
        change η * D = 100000 * (α * D) at hηD
        linarith only [hJ₁, hf, hηD, hAD, show 0 ≤ (D : ℝ) by positivity]
      exact_mod_cast hu
    have hsd : 4 * s ≤ D := by
      have hu : 4 * (s : ℝ) ≤ D := by linarith only [hs₂, hAD, hA]
      exact_mod_cast hu
    exact num_bound n m i D s A (by omega) hA (by linarith only [hAD, hA])
      (by omega) (by omega) hmi hupp
  · apply walk_bound n s q A (by omega) hlog hD hlow
    · rw [hq]; exact Nat.le_ceil _
    · rw [hq]; exact (Nat.ceil_lt_add_one (by positivity)).le

end BallBounds

end

-- WordQuotients.lean
section

/-!
## Equation (9) and the quotient decomposition for B_W

Every summation index consists of a permutation h, an m-set Q, the
ordered image of Q and two elements of the actual ball. Zero weights
pad out impossible choices. No quotient data are assumed.
-/
open Finset LowDegree BoundaryDecay _root_.BabaiDiameter.Complement MatrixTransfer
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {S : Finset (Equiv.Perm V)} {W m i s : ℕ}

/-- The choices given by `PairWeights.Idx V ↥(ball S W) (Tuple V m) m`. -/
abbrev Choices (S : Finset (Equiv.Perm V)) (W m : ℕ) :=
  PairWeights.Idx V ↥(ball S W) (Tuple V m) m

/-- The images given by `label`. -/
def images (S : Finset (Equiv.Perm V)) (W m : ℕ) :
    Layer V m → ↥(ball S W) → Tuple V m := label

/-- The element given by `Subtype.val`. -/
def element (S : Finset (Equiv.Perm V)) (W : ℕ) : ↥(ball S W) → Equiv.Perm V :=
  Subtype.val

theorem agree (S : Finset (Equiv.Perm V)) (W m : ℕ) (Q : Layer V m)
    (b c : ↥(ball S W)) (he : images S W m Q b = images S W m Q c) :
    ∀ v ∈ Q.val, element S W b v = element S W c v := (label_iff Q b c).mp he

/-- The identity cap given by `((Fintype.card V).descFactorial m : ℝ) / (ball S W).card`. -/
def identityCap (S : Finset (Equiv.Perm V)) (W m : ℕ) : ℝ :=
  ((Fintype.card V).descFactorial m : ℝ) / (ball S W).card

/-- The exponent given by `Real.log (ball S W).card / Real.log (Fintype.card V)`. -/
def exponent (S : Finset (Equiv.Perm V)) (W : ℕ) : ℝ :=
  Real.log (ball S W).card / Real.log (Fintype.card V)

theorem diag_bound (S : Finset (Equiv.Perm V)) (W : ℕ)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (x : Tuple V i) :
    PairWeights.diag (images S W m) x ≤ identityCap S W m := by
  have h := PairWeights.diagonal hi hm (images S W m) x
  rw [label_card, Fintype.card_coe] at h
  exact h

theorem identity_bound (S : Finset (Equiv.Perm V)) (W : ℕ)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 1 < Fintype.card V) (x : Tuple V i) :
    PairWeights.diag (images S W m) x ≤
      (Fintype.card V : ℝ) ^ ((m : ℝ) - exponent S W) :=
  (diag_bound S W hi hm x).trans
    (BallBounds.identity_bound _ _ _ hn (card_pos.mpr ⟨1, one_mem S W⟩))

theorem distinct (x : Tuple V i) (j : Choices S W m)
    (hj : PairWeights.mass (images S W m) x j ≠ 0) : j.2.2.2.1 ≠ j.2.2.2.2 := by
  intro he
  exact hj (ite_eq_left he)

theorem fixed_eq (x : Tuple V i) (j : Choices S W m)
    (hj : PairWeights.mass (images S W m) x j ≠ 0) :
    (fixed (PairKernel.quotient (element S W) x j)).card + i =
      (fixed (j.2.2.2.2.val⁻¹ * j.2.2.2.1.val)).card := by
  rw [← agreements_eq]
  exact PairKernel.fixed_card (element S W) (images S W m) (agree S W m) x j hj

/-- The general F-i bound, without the numerical support hypothesis. -/
theorem fixed_le {F : ℕ}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2 * W), g ≠ 1 → (fixed g).card ≤ F)
    (x : Tuple V i) (j : Choices S W m)
    (hj : PairWeights.mass (images S W m) x j ≠ 0) :
    (fixed (PairKernel.quotient (element S W) x j)).card ≤ F-i := by
  have he := fixed_eq x j hj
  have hn : j.2.2.2.2.val⁻¹ * j.2.2.2.1.val ≠ 1 :=
    fun h => distinct x j hj (Subtype.ext (inv_mul_eq_one.mp h).symm)
  have hb := hF _ (quotient_mem hs j.2.2.2.1.property j.2.2.2.2.property) hn
  omega

theorem few (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (x : Tuple V i) (j : Choices S W m)
    (hj : PairWeights.mass (images S W m) x j ≠ 0) :
    100 * (fixed (PairKernel.quotient (element S W) x j)).card <
      49 * (Fintype.card V - i) := by
  have he := fixed_eq x j hj
  have hb := fixed_lt hs h _ _ (distinct x j hj)
  omega

/-- Entrywise expansion of the actual word-ball field on a prefix complement. -/
theorem entries (S : Finset (Equiv.Perm V)) (W m : ℕ)
    (x : Tuple V i) (z t : Fin s ↪ ↥(outside x)) :
    PairKernel.field s i (element S W) (images S W m)
      (index x, InvariantEntries.lift x z, InvariantEntries.lift x t) =
    InvariantMixture.kernel (PairWeights.diag (images S W m) x)
      (PairWeights.mass (images S W m) x)
      (PairKernel.quotient (element S W) x) z t :=
  PairKernel.entries (element S W) (images S W m) (agree S W m) x z t

/-- Construct the former structural hypothesis of the conditional mixing
theorem, with the sharper falling-factorial bound for the identity mass. -/
def quotientData (s : ℕ) (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) :
    QuotientExpansion.Data (Choices S W m)
      (PairKernel.field s i (element S W) (images S W m)) (identityCap S W m) where
  diag := PairWeights.diag (images S W m)
  diagonal := diag_bound S W hi hm
  perm := PairKernel.quotient (element S W)
  mass := PairWeights.mass (images S W m)
  nonneg := PairWeights.nonneg (images S W m)
  total := PairWeights.total hi hm (images S W m)
  few x j hj := by
    have hb := few hs h x j hj
    omega
  entries := entries S W m

end
end WordBall

end

-- RestrictionCount.lean
section

/-!
# Counting restrictions on a fixed set

A label is the ordered image of Q. We sum only over labels that occur
on the word ball. Each corresponding class contributes exactly one
copy of the uniform point mass to the coefficient of the identity.
-/

namespace RestrictionCount
open Finset LowDegree WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {m s : ℕ}
    (S : Finset (Equiv.Perm V)) (W : ℕ) (Q : Layer V m)

/-- The labels given by `univ.image (images S W m Q)`. -/
def labels : Finset (Tuple V m) := univ.image (images S W m Q)

/-- The filtered set `univ.filter (fun b => images S W m Q b = l)` used by `RestrictionCount`. -/
def fiber (l : Tuple V m) : Finset ↥(ball S W) :=
  univ.filter (fun b => images S W m Q b = l)

/-- The weight given by `BallMixing.weights (images S W m) (uniformWeight ↥(ball S W)) Q`. -/
abbrev weight (Q : Layer V m) :=
  BallMixing.weights (images S W m) (uniformWeight ↥(ball S W)) Q

theorem unit_ne : (1 : ℝ) / (ball S W).card ≠ 0 :=
  div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨1, one_mem S W⟩).ne')

theorem weight_eq (l : Tuple V m) (b : ↥(ball S W)) :
    weight S W Q l b =
      if images S W m Q b = l then (1 : ℝ) / (ball S W).card else 0 := by
  simp only [weight, BallMixing.weights, uniformWeight, Fintype.card_coe, one_div]

theorem fiber_mass (l : Tuple V m) :
    (∑ b, weight S W Q l b) = (fiber S W Q l).card * ((1 : ℝ) / (ball S W).card) := by
  simp only [weight_eq, ← sum_filter, sum_const, nsmul_eq_mul, fiber]

theorem support :
    (univ.filter fun l => (∑ b, weight S W Q l b) ≠ 0) = labels S W Q := by
  ext l
  simp only [mem_filter, mem_univ, true_and, fiber_mass, mul_ne_zero_iff,
    and_iff_left (unit_ne S W), Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  simp [Finset.Nonempty, fiber, labels]

/-- The contribution of equal pairs b = c, before averaging over Q. -/
def diag : ℝ := ∑ l, ∑ b, weight S W Q l b * weight S W Q l b / (∑ k, weight S W Q l k)

theorem diagonal : diag S W Q = ((labels S W Q).card : ℝ) / (ball S W).card := by
  have hv (l : Tuple V m) (b : ↥(ball S W)) :
      weight S W Q l b = 0 ∨ weight S W Q l b = 1 / (Fintype.card ↥(ball S W) : ℝ) := by
    rw [weight_eq, Fintype.card_coe]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [diag, ClassField.diagonal_mass (weight S W Q) hv, support, Fintype.card_coe]

theorem diagonal_le : diag S W Q ≤ identityCap S W m := by
  rw [diagonal, identityCap, ← label_card]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

theorem power_bound (hn : 1 < Fintype.card V) :
    diag S W Q ≤ (Fintype.card V : ℝ) ^ ((m : ℝ) - exponent S W) :=
  (diagonal_le S W Q).trans
    (BallBounds.identity_bound _ _ _ hn (card_pos.mpr ⟨1, one_mem S W⟩))

end
end RestrictionCount

end

-- BlockNumbers.lean
section

/-!
# Numerical choices for a block

Write L for log n. Both possible block lengths are covered by the
interval from ⌊αD/L⌋ to twice this quantity. The integer part in the
choice of m costs less than one in the estimate of m − i.
-/

namespace BlockNumbers

theorem choices (D J i s : ℕ) (L η α : ℝ) (hL : 1 ≤ L) (ha : 0 < α)
    (he : 100000 * α = η) (heta : η ≤ 1 / 2) (hA : 100 * L ≤ α * D)
    (hJ : D ≤ J) (hJ' : 2 * J ≤ 3 * D) (hi : i ≤ J)
    (hs : ⌊α * D / L⌋₊ ≤ s) (hs' : s ≤ 2 * ⌊α * D / L⌋₊) :
    let m := J + ⌊η * D / 2⌋₊
    i ≤ m ∧ 0 < m ∧ m ≤ 2 * D ∧ 1000 * (α * D) ≤ D ∧
      32000 * (α * D) ≤ ((m-i : ℕ) : ℝ) ∧ 1 ≤ s ∧ 100 * s ≤ D ∧
      (s : ℝ) * L ≤ 2 * (α * D) ∧ α * D ≤ 2 * (s : ℝ) * L := by
  intro m
  have hLp : 0 < L := by linarith only [hL]
  have hη : 0 < η := by linarith only [he, ha]
  have hηD : η * D = 100000 * (α * D) := by rw [← he, mul_assoc]
  have hsmall : 200000 * (α * D) ≤ D := by
    linarith only [hηD, mul_le_mul_of_nonneg_right heta (Nat.cast_nonneg (α := ℝ) D)]
  have hD : 0 < D := Nat.cast_pos.mp (show (0 : ℝ) < D by linarith only [hL, hA, hsmall])
  have hJm : J ≤ m := Nat.le_add_right _ _
  have him := hi.trans hJm
  have hlow : 1 ≤ s := by
    apply le_trans _ hs
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hLp]
    linarith only [hA, hL]
  have hsL : (s : ℝ) * L ≤ 2 * (α * D) := by
    have htop : (s : ℝ) ≤ 2 * (⌊α * D / L⌋₊ : ℝ) := by exact_mod_cast hs'
    have hfloor := (le_div_iff₀ hLp).mp (Nat.floor_le (show 0 ≤ α * D / L by positivity))
    linarith only [hfloor, mul_le_mul_of_nonneg_right htop hLp.le]
  refine ⟨him, hD.trans_le (hJ.trans hJm), ?_, ?_, ?_, hlow, ?_, hsL, ?_⟩
  · have hJr : 2 * (J : ℝ) ≤ 3 * D := by exact_mod_cast hJ'
    have hfloor := Nat.floor_le (show 0 ≤ η * D / 2 by positivity)
    have hub : (J : ℝ) + (⌊η * D / 2⌋₊ : ℝ) ≤ 2 * D := by
      linarith only [hJr, hfloor, hηD, hsmall, Nat.cast_nonneg (α := ℝ) D]
    exact_mod_cast hub
  · linarith only [hsmall, hA, hL]
  · rw [Nat.cast_sub him]
    unfold m
    rw [Nat.cast_add]
    have hir : (i : ℝ) ≤ J := Nat.cast_le.mpr hi
    linarith only [hir, Nat.lt_floor_add_one (η * D / 2), hηD, hA, hL]
  · have hub : 100 * (s : ℝ) ≤ D := by
      linarith only [hsL, hsmall, hL, hA,
        mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) s)]
    exact_mod_cast hub
  · have hsr : (⌊α * D / L⌋₊ : ℝ) ≤ s := Nat.cast_le.mpr hs
    have hfloor := (div_lt_iff₀ hLp).mp (Nat.lt_floor_add_one (α * D / L))
    linarith only [hfloor, mul_le_mul_of_nonneg_right hsr hLp.le, hA, hL]

end BlockNumbers

end

-- Accuracy.lean
section

/-!
# From total variation on tuples to an operator bound

Subtract the uniform matrix. Inversion symmetry gives the same absolute
sum bound in each column as in each row. Weighted Cauchy--Schwarz then
gives the operator bound. The subtraction does not change the walk on
vectors of mean zero.
-/

namespace Accuracy
open Finset LowDegree

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

/-- Every row on ordered D-tuples has total variation distance at most
exp(−10D) from the uniform law. -/
def Accurate (D : ℕ) (σ : Equiv.Perm V → ℝ) : Prop :=
  ∀ z : Tuple V D, (∑ t : Tuple V D,
    |(∑ g : Equiv.Perm V, if onTuple D g z = t then σ g else 0) -
      (Fintype.card (Tuple V D) : ℝ)⁻¹|) / 2 ≤ Real.exp (-10 * D)

/-- The numerical entry used in the accuracy estimate. -/
noncomputable def entry (σ : Equiv.Perm V → ℝ) (z t : Tuple V D) : ℝ :=
  (∑ g : Equiv.Perm V, if onTuple D g z = t then σ g else 0) -
    (Fintype.card (Tuple V D) : ℝ)⁻¹

lemma entry_symm (σ : Equiv.Perm V → ℝ) (hinv : ∀ g, σ g⁻¹ = σ g)
    (z t : Tuple V D) : entry σ z t = entry σ t z := by
  unfold entry
  congr 1
  apply Fintype.sum_equiv (Equiv.inv _)
  intro g
  change (if onTuple D g z = t then σ g else 0) =
    (if onTuple D g⁻¹ t = z then σ g⁻¹ else 0)
  have he : onTuple D g z = t ↔ onTuple D g⁻¹ t = z := by
    constructor
    · intro e
      rw [← e, ← onTuple_mul, inv_mul_cancel, onTuple_one]
    · intro e
      rw [← e, ← onTuple_mul, mul_inv_cancel, onTuple_one]
  simp only [he, hinv]

lemma centered_action (σ : Equiv.Perm V → ℝ) (u : Rows (Tuple V D))
    (hu : (∑ t, u t) = 0) (z : Tuple V D) :
    walk σ (onTuple D) u z = ∑ t, entry σ z t * u t := by
  rw [walk_apply]
  unfold entry
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hu, mul_zero, sub_zero]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  simp [ite_mul]

lemma row_sq {X : Type*} [Fintype X] (a v : X → ℝ)
    {r : ℝ} (hr : (∑ t, |a t|) ≤ r) :
    (∑ t, a t * v t) ^ 2 ≤ r * ∑ t, |a t| * (v t) ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ
    (fun t => Real.sqrt |a t|) (fun t => Real.sqrt |a t| * |v t|)
  have he (t : X) : Real.sqrt |a t| * (Real.sqrt |a t| * |v t|) = |a t * v t| := by
    rw [← mul_assoc, ← sq, Real.sq_sqrt (abs_nonneg _), abs_mul]
  simp only [he, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs] at hcs
  calc
    _ = |∑ t, a t * v t|^2 := (sq_abs _).symm
    _ ≤ (∑ t, |a t * v t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _
    _ ≤ (∑ t, |a t|) * ∑ t, |a t| * (v t) ^ 2 := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_right hr
      (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))

lemma norm_sq {X : Type*} [Fintype X] (u : Rows X) :
    ‖u‖ ^ 2 = ∑ t, (u t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Real.inner_apply, sq]

theorem spectral (σ : Equiv.Perm V → ℝ) (hinv : ∀ g, σ g⁻¹ = σ g)
    (h : Accurate D σ) (u : Rows (Tuple V D)) (hu : (∑ x, u x) = 0) :
    ‖walk σ (onTuple D) u‖ ≤ (2 * Real.exp (-10 * D)) * ‖u‖ := by
  let r := 2 * Real.exp (-10 * D)
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hrow (z : Tuple V D) : (∑ t, |entry σ z t|) ≤ r := by
    unfold entry r
    rw [mul_comm]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (h z)
  have hcol (t : Tuple V D) : (∑ z, |entry σ z t|) ≤ r := by
    simp_rw [fun z => entry_symm σ hinv z t]
    exact hrow t
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [norm_sq, mul_pow, norm_sq]
  calc
    _ ≤ ∑ z, r * ∑ t, |entry σ z t| * (u t) ^ 2 := by
      apply sum_le_sum
      intro z _
      rw [centered_action σ u hu]
      exact row_sq (entry σ z) (fun t => u t) (hrow z)
    _ = r * ∑ t, (∑ z, |entry σ z t|) * (u t) ^ 2 := by
      rw [← mul_sum, sum_comm]
      simp only [sum_mul]
    _ ≤ r * ∑ t, r * (u t) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hcol t) (sq_nonneg _)) hr
    _ = _ := by rw [← mul_sum, ← mul_assoc, ← sq]

end Accuracy

end

-- WordMixing.lean
section

/-! ## Conditional contraction with a uniform word from the actual ball -/
open Finset LowDegree LayerNorm PrefixMixing MatrixTransfer
namespace WordBall
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W i m s D : ℕ}

/-- The experiment data in the word ball construction. -/
def experiment (S : Finset (Equiv.Perm V)) (W i s : ℕ)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g) (hone : ∑ g, σ g = 1) :=
  ClassWalk.walk i s (element S W) σ (uniformWeight _) hσ hone
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) uniformWeight_sum

/-- The tv given by `(∑ x, |(∑ z, μ x z) - (Fintype.card (Tuple V i) : ℝ)⁻¹|) / 2`. -/
def tv (μ : Tuple V i → (Fin s → V) → ℝ) : ℝ :=
  (∑ x, |(∑ z, μ x z) - (Fintype.card (Tuple V i) : ℝ)⁻¹|) / 2

/-- The law is independent of all the auxiliary restriction choices. -/
theorem step (S : Finset (Equiv.Perm V)) (W i s : ℕ)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g) (hone : ∑ g, σ g = 1)
    (f : Tuple V i → (Fin s → V) → ℝ) (x : Tuple V i) (z : Fin s → V) :
    (experiment S W i s σ hσ hone).step f x z =
      ∑ h, σ h * ((∑ a : ↥(ball S W),
        f (onTuple i (h.trans a.val) x) (postperm (Fin s) (h.trans a.val) z)) /
          (ball S W).card) := by
  unfold Walk.step
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro h _
  simp only [experiment, ClassWalk.walk, ClassWalk.move, element, uniformWeight,
    Fintype.card_coe, div_eq_mul_inv, sum_mul, mul_sum]
  apply sum_congr rfl
  intro a _
  ring

/-- Equation (M). The quotient expansion, its weights and its fixed-point
bounds are now conclusions of the word-ball construction. -/
theorem mean_test (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2 * s ≤ D) (hn : D ≤ Fintype.card V)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (p δ r : ℝ) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hrate : identityCap S W m + (4 / 5 : ℝ) ^ s + δ ≤ r ^ 2)
    (hnum : (max ξ (beta m i (D-2 * s))) ^ 2 * (Fintype.card V : ℝ) ^ s ≤ p * δ ^ 2)
    (hsize : 100 * s ≤ Fintype.card V - i)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z)
    (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |((experiment S W i s σ hσ hone).step ^[q] f) x z|) ≤
      tv μ + (q : ℝ) * p + r ^ q * Real.sqrt ((Fintype.card V : ℝ) ^ s) := by
  have hc : 0 < Fintype.card (Tuple V i) := by
    rw [label_card, Nat.descFactorial_pos]
    exact hi.trans hm
  have hc1 : (∑ _x : Tuple V i, (Fintype.card (Tuple V i) : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  exact BallMixing.mean_test hi hm hs hn σ hσ hone hinv hξ hmix (element S W)
    (uniformWeight _) (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) uniformWeight_sum
    (images S W m) (agree S W m) _ p δ _ r (by positivity) hc1 hδ hr hrate hnum
    (QuotientExpansion.toQuotients (M := ClassField.field s (element S W)
      (BallMixing.weights (images S W m) (uniformWeight _))) (quotientData s hsymm h hi hm))
    hsize q hf hf1 μ hμ hprob

/-- Proposition 9 through (14). The accuracy assumption is total variation
on D-tuples. No matrix or quotient estimate is a hypothesis. -/
theorem block_estimate (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    {J : ℕ} (η α : ℝ) (ha : 0 < α) (he : 100000 * α = η) (heta : η ≤ 1 / 2)
    (hn : 1 < Fintype.card V) (hlog : 1 ≤ Real.log (Fintype.card V))
    (hlarge : 3 * D ≤ Fintype.card V) (hD : 100 * Real.log (Fintype.card V) ≤ α * D)
    (hJ : D ≤ J) (hJ₁ : (J : ℝ) ≤ (1 + α / 1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - η) * exponent S W) (hi : i ≤ J)
    (hs : ⌊α * D / Real.log (Fintype.card V)⌋₊ ≤ s)
    (hs' : s ≤ 2 * ⌊α * D / Real.log (Fintype.card V)⌋₊)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g)
    (hmix : Accuracy.Accurate D σ)
    {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z)
    (hprob : (∑ x, ∑ z, μ x z) = 1) :
    let q := ⌈100000 * Real.log (Fintype.card V)⌉₊
    (∑ x, ∑ z, μ x z * |((experiment S W i s σ hσ hone).step ^[q] f) x z|) ≤
      tv μ + Real.exp (-50 * (α * D)) := by
  intro q
  let m := J + ⌊η * D / 2⌋₊
  have hη : 0 ≤ η := by linarith only [he, ha]
  have hJ' : 2 * J ≤ 3 * D := by
    have hle := mul_le_mul_of_nonneg_right
      (show 1 + α / 1000 ≤ (3 : ℝ) / 2 by linarith only [he, heta]) (Nat.cast_nonneg (α := ℝ) D)
    have h' : 2 * (J : ℝ) ≤ 3 * D := by linarith only [hJ₁, hle]
    exact_mod_cast h'
  obtain ⟨him, _, hm, _, _, _, hsD, _, _⟩ :=
    BlockNumbers.choices D J i s _ η α hlog ha he heta hD hJ hJ' hi hs hs'
  change i ≤ m at him
  change m ≤ 2 * D at hm
  obtain ⟨hrate, hnum, hwalk⟩ := BallBounds.paper_bounds (Fintype.card V) m i D J s q
    (ball S W).card η α hn (card_pos.mpr ⟨1, one_mem S W⟩) hlog hη
    (by linarith only [heta]) he hD hJ hJ₁ hJ₂ rfl hi hs hs' rfl
  have hb := mean_test hsymm h him (by omega) (by omega : 2 * s ≤ D) (by omega)
    σ hσ hone hinv (by positivity : 0 ≤ 2 * Real.exp (-10 * D)) (Accuracy.spectral σ hinv hmix)
    (Real.exp (-100 * (α * D))) (Real.exp (-100 * (α * D))) (Real.exp (-(s : ℝ) / 20))
    (Real.exp_pos _) (Real.exp_pos _).le hrate hnum (by omega) q hf hf1 μ hμ hprob
  rw [add_assoc] at hb
  exact hb.trans (add_le_add le_rfl hwalk)

end
end WordBall

end

-- ClassFrobenius.lean
section

/-!
# The squared Frobenius norm of the restriction matrix

For a fixed input z, write its row as a convex combination indexed by a
class and one permutation. Each summand is a relabelling of the conditional
distribution of the image of z. Its squared norm is independent of that
permutation. The weighted sum of these squared norms is the diagonal entry.
-/

namespace ClassField
open Finset LowDegree
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L] {m s : ℕ}

lemma weighted_sq (w v : L → A → ℝ) (hw : ∀ l b, 0 ≤ w l b)
    (hone : (∑ l, ∑ b, w l b) = 1) :
    (∑ l, ∑ b, w l b * v l b) ^ 2 ≤ ∑ l, ∑ b, w l b * (v l b) ^ 2 := by
  let M := ∑ l, ∑ b, w l b * v l b
  have hv : 0 ≤ ∑ l, ∑ b,
      (w l b * (v l b) ^ 2 - (2 * M) * (w l b * v l b) + M ^ 2 * w l b) := by
    apply sum_nonneg
    intro l _
    apply sum_nonneg
    intro b _
    convert mul_nonneg (hw l b) (sq_nonneg (v l b - M)) using 1
    ring
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hone] at hv
  unfold M at hv
  linarith only [hv]

/-- Unnormalized distribution of the image of z within a single class. -/
noncomputable def pushed (a : A → Equiv.Perm V) (w : A → ℝ)
    (z y : Tuple V s) : ℝ :=
  ∑ b, if onTuple s (a b) z = y then w b else 0

omit [Fintype V] in
lemma row_expansion (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (Q : Layer V m) (z t : Tuple V s) :
    field s a u (Q, z, t) =
      ∑ l, ∑ b, u Q l b * (pushed a (u Q l) z (onTuple s (a b) t) / ∑ c, u Q l c) := by
  rw [field_apply]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  unfold pushed
  rw [← mul_div_assoc, mul_sum, sum_div]
  apply sum_congr rfl
  intro c _
  split
  · rw [mul_comm]
  · simp

lemma pushed_sq (a : A → Equiv.Perm V) (w : A → ℝ) (z : Tuple V s) :
    (∑ y, pushed a w z y ^ 2) = ∑ b, w b * pushed a w z (onTuple s (a b) z) := by
  calc
    _ = ∑ y, ∑ b, (if onTuple s (a b) z = y then w b else 0) * pushed a w z y := by
      apply sum_congr rfl
      intro y _
      rw [← sum_mul, pow_two]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      simp [ite_mul]

lemma class_second_moment (a : A → Equiv.Perm V) (w : A → ℝ) (z : Tuple V s) :
    (∑ b, w b * ∑ t, (pushed a w z (onTuple s (a b) t) / ∑ c, w c) ^ 2) =
      ∑ b, w b * (pushed a w z (onTuple s (a b) z) / ∑ c, w c) := by
  have he (b : A) : (∑ t, (pushed a w z (onTuple s (a b) t) / ∑ c, w c) ^ 2) =
      ∑ y, (pushed a w z y / ∑ c, w c) ^ 2 :=
    Equiv.sum_comp (onTuple s (a b)) (fun y => (pushed a w z y / ∑ c, w c) ^ 2)
  simp only [he, ← sum_mul]
  simp only [div_pow, ← mul_div_assoc, ← sum_div]
  rw [pushed_sq]
  by_cases h : (∑ c, w c) = 0
  · simp [h]
  · rw [pow_two, mul_div_mul_left _ _ h]

/-- The estimate holds for each row separately. -/
theorem row_sq_le_diag (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (h1 : ∀ Q, ∑ l, ∑ b, u Q l b = 1)
    (Q : Layer V m) (z : Tuple V s) :
    (∑ t, field s a u (Q, z, t) ^ 2) ≤ field s a u (Q, z, z) := by
  simp only [row_expansion]
  calc
    _ ≤ ∑ t, ∑ l, ∑ b, u Q l b *
          (pushed a (u Q l) z (onTuple s (a b) t) / ∑ c, u Q l c) ^ 2 := by
      apply sum_le_sum
      intro t _
      exact weighted_sq (u Q) (fun l b =>
        pushed a (u Q l) z (onTuple s (a b) t) / ∑ c, u Q l c) (hu Q) (h1 Q)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [sum_comm]
      simp only [← mul_sum]
      exact class_second_moment a (u Q l) z

theorem frob_trace (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (h1 : ∀ Q, ∑ l, ∑ b, u Q l b = 1)
    (Q : Layer V m) :
    (∑ z, ∑ t, field s a u (Q, z, t) ^ 2) ≤ ∑ z, field s a u (Q, z, z) :=
  sum_le_sum fun z _ => row_sq_le_diag s a u hu h1 Q z

end ClassField

end

-- BallTrace.lean
section

/-!
# Trace of the field on single points

For distinct elements b and c, the points giving a diagonal entry
are precisely the fixed points of the nonidentity quotient c⁻¹ b.
For equal elements every point contributes.
-/

namespace WordBall
open Finset LowDegree RestrictedQuotient
variable {V : Type*} [Fintype V] [DecidableEq V] {m F : ℕ}
    {S : Finset (Equiv.Perm V)} {W : ℕ}

/-- The single given by `⟨fun _ => z, fun _ _ _ => Subsingleton.elim _ _⟩`. -/
def single (z : V) : Tuple V 1 :=
  ⟨fun _ => z, fun _ _ _ => Subsingleton.elim _ _⟩

theorem trace_pair (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2 * W), g ≠ 1 → (BoundaryDecay.fixed g).card ≤ F)
    (b c : ↥(ball S W)) (p : ℝ) (hp : 0 ≤ p) :
    (∑ z : V, if onTuple 1 b.val (single z) = onTuple 1 c.val (single z)
      then p else 0) ≤ (F : ℝ) * p + if b = c then (Fintype.card V : ℝ) * p else 0 := by
  have hhit : (univ.filter (fun z : V =>
      onTuple 1 b.val (single z) = onTuple 1 c.val (single z))) =
      agreements b.val c.val := by
    ext z
    rw [mem_filter, and_iff_right (mem_univ _), mem_agreements]
    exact ⟨fun he => congrArg (fun t : Tuple V 1 => t 0) he,
      fun he => Function.Embedding.ext fun _ => he⟩
  rw [← sum_filter, hhit, sum_const, nsmul_eq_mul]
  by_cases he : b = c
  · rw [ite_eq_left he]
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hp)
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hp))
  · have hne : c.val⁻¹ * b.val ≠ 1 :=
      fun h => he (Subtype.ext (inv_mul_eq_one.mp h).symm)
    rw [ite_eq_right he, add_zero, agreements_eq]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hF _ (quotient_mem hs b.property c.property) hne)) hp

/-- The estimate with the exact coefficient of the identity. -/
theorem trace_le_diag (Q : Layer V m) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2 * W), g ≠ 1 → (BoundaryDecay.fixed g).card ≤ F) :
    (∑ z : V, ClassField.field 1 (element S W)
      (BallMixing.weights (images S W m) (uniformWeight _)) (Q, single z, single z)) ≤
        (F : ℝ) + (Fintype.card V : ℝ) * RestrictionCount.diag S W Q := by
  let u := RestrictionCount.weight S W Q
  let p (l : Tuple V m) (b c : ↥(ball S W)) := u l b * u l c / (∑ k, u l k)
  have hu (l : Tuple V m) (b : ↥(ball S W)) : 0 ≤ u l b := by
    unfold u
    rw [RestrictionCount.weight_eq]
    split
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hp (l : Tuple V m) (b c : ↥(ball S W)) : 0 ≤ p l b c :=
    div_nonneg (mul_nonneg (hu l b) (hu l c)) (sum_nonneg fun k _ => hu l k)
  have ht : (∑ l, ∑ b, ∑ c, p l b c) = 1 := by
    simp only [p, ClassField.class_mass]
    rw [sum_comm]
    simp only [u, RestrictionCount.weight, BallMixing.weights, sum_ite_eq,
      mem_univ, ↓reduceIte, uniformWeight_sum]
  calc
    _ ≤ ∑ l, ∑ b, ∑ c, ((F : ℝ) * p l b c +
        if b = c then (Fintype.card V : ℝ) * p l b c else 0) := by
      simp only [ClassField.field_apply]
      rw [sum_comm]
      refine sum_le_sum fun l _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun c _ => trace_pair hs hF b c _ (hp l b c)
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum, ht, mul_one]
      rfl

theorem trace_le (Q : Layer V m) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hn : 1 < Fintype.card V)
    (hF : ∀ g ∈ ball S (2 * W), g ≠ 1 → (BoundaryDecay.fixed g).card ≤ F) :
    (∑ z : V, ClassField.field 1 (element S W)
      (BallMixing.weights (images S W m) (uniformWeight _)) (Q, single z, single z)) ≤
        (F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W) := by
  have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [add_sub_assoc, Real.rpow_add hn', Real.rpow_one]
  exact (trace_le_diag Q hs hF).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (RestrictionCount.power_bound S W Q hn) hn'.le))

end WordBall

end

end BabaiDiameter

namespace BabaiDiameter

-- SingleLetter.lean
section

/-!
# The one-point estimate (10)

For a single fixed input x, right multiplication by a transposition away
from x identifies all the off-diagonal fibers. The diagonal fiber is
counted by choosing the image of x uniformly.
-/

open Finset BoundaryDecay Conjugation
namespace SingleLetter
noncomputable section

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

/--
The mean given by `(∑ h : Equiv.Perm V, f (h.symm (w (h x)))) / (Fintype.card (Equiv.Perm V)
: ℝ)`.
-/
def mean (w : Equiv.Perm V) (f : V → ℝ) (x : V) : ℝ :=
  (∑ h : Equiv.Perm V, f (h.symm (w (h x)))) / (Fintype.card (Equiv.Perm V) : ℝ)

/-- The scalar given by `((fixed w).card - 1 : ℝ) / ((Fintype.card V : ℝ) - 1)`. -/
def scalar (w : Equiv.Perm V) : ℝ :=
  ((fixed w).card - 1 : ℝ) / ((Fintype.card V : ℝ) - 1)

omit [Fintype V] [DecidableEq V] in
lemma eval_balanced (x : V) : Balanced (fun h : Equiv.Perm V => h x) := by
  classical
  intro y z
  let p := Equiv.swap y z
  let e : Equiv.Perm (Equiv.Perm V) :=
    { toFun h := h.trans p
      invFun h := h.trans p.symm
      left_inv := by intro h; ext; simp
      right_inv := by intro h; ext; simp }
  refine ⟨e, fun h => ?_⟩
  change h x = y ↔ p (h x) = z
  rw [← p.injective.eq_iff (a := h x) (b := y), show p y = z by simp [p]]

theorem mean_eq (hn : 2 ≤ Fintype.card V) (w : Equiv.Perm V)
    (f : V → ℝ) (hf : (∑ x, f x) = 0) (x : V) :
    mean w f x = scalar w * f x := by
  let u (h : Equiv.Perm V) := h.symm (w (h x))
  let μ (t : V) := ∑ h, if u h = t then (1 : ℝ) else 0
  let N := (Fintype.card V : ℝ)
  let H := (Fintype.card (Equiv.Perm V) : ℝ)
  let b := ((fixed w).card : ℝ)
  have hn' : (2 : ℝ) ≤ N := by unfold N; exact_mod_cast hn
  have hn0 : 0 < N := by linarith
  have hd : μ x = H * (b / N) := by
    have h := sum_balanced (eval_balanced x) (fun t => if w t = t then (1 : ℝ) else 0)
    have hb : (∑ t, if w t = t then (1 : ℝ) else 0) = b := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [hb] at h
    simpa only [μ, u, Equiv.symm_apply_eq] using h
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨y, hy⟩ := exists_ne x
  let K := μ y
  have hoff (t : V) (ht : t ≠ x) : μ t = K := by
    let p := Equiv.swap y t
    have hx : p x = x := Equiv.swap_apply_of_ne_of_ne hy.symm ht.symm
    let e : Equiv.Perm (Equiv.Perm V) :=
      { toFun h := p.symm.trans h
        invFun h := p.trans h
        left_inv := by intro h; ext; simp
        right_inv := by intro h; ext; simp }
    have hu (h : Equiv.Perm V) : u (e h) = p (u h) := by
      change p (h.symm (w (h (p.symm x)))) = p (u h)
      rw [show p.symm x = x from p.symm_apply_eq.mpr hx.symm]
    unfold K μ
    rw [← Equiv.sum_comp e (fun h => if u h = t then (1 : ℝ) else 0)]
    apply sum_congr rfl
    intro h _
    have he : p (u h) = t ↔ u h = y := by
      have hh := p.injective.eq_iff (a := u h) (b := y)
      rw [show p y = t by simp [p]] at hh
      exact hh
    simp only [hu, he]
  have hsum (g : V → ℝ) :
      (∑ h, g (u h)) = (μ x - K) * g x + K * ∑ t, g t := by
    calc
      _ = ∑ h, ∑ t, (if u h = t then (1 : ℝ) else 0) * g t := by simp
      _ = ∑ t, μ t * g t := by rw [sum_comm]; simp only [μ, sum_mul]
      _ = ∑ t, ((if x = t then μ x - K else 0) + K) * g t := by
        apply sum_congr rfl
        intro t _
        by_cases ht : t = x
        · simp [ht]
        · simp [Ne.symm ht, hoff t ht]
      _ = _ := by simp [add_mul, sum_add_distrib, ite_mul, mul_sum]
  have count : H = μ x - K + K * N := by
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using hsum (fun _ => 1)
  have hh : H ≠ 0 := by unfold H; positivity
  have hc : (μ x - K) / H = (b - 1) / (N - 1) := by
    have hfix : μ x * N = H * b := by
      rw [hd, mul_assoc, div_mul_cancel₀ _ hn0.ne']
    apply (div_eq_div_iff hh (by linarith : N - 1 ≠ 0)).mpr
    linarith
  change (∑ h, f (u h)) / H = (b - 1) / (N - 1) * f x
  rw [hsum, hf, mul_zero, add_zero, mul_div_right_comm, hc]

theorem scalar_le (hn : 2 ≤ Fintype.card V) (w : Equiv.Perm V)
    (F : ℕ) (hF : (fixed w).card ≤ F) :
    |scalar w| ≤ (F + 1 : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hF' : ((fixed w).card : ℝ) ≤ F := by exact_mod_cast hF
  have hN : 0 ≤ (Fintype.card V : ℝ) - 1 := by linarith
  rw [scalar, abs_div, abs_of_nonneg hN]
  apply div_le_div_of_nonneg_right _ hN
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (fixed w).card]

/-- The identity has mass d. All other terms are uniform conjugates. -/
def mixture (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V) (f : V → ℝ) (x : V) :=
  d * f x + ∑ j, b j * mean (w j) f x

theorem mixture_eq (hn : 2 ≤ Fintype.card V)
    (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (f : V → ℝ) (hf : (∑ x, f x) = 0) (x : V) :
    mixture d b w f x = (d + ∑ j, b j * scalar (w j)) * f x := by
  simp only [mixture, mean_eq hn _ f hf, add_mul, sum_mul, mul_assoc]

/-- Equation (10) on the complement, with N the complement size, F the
fixed point bound there and a the upper bound for the identity weight. -/
theorem mixture_scalar_le (hn : 2 ≤ Fintype.card V)
    (d a : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V) (F : ℕ)
    (hd : 0 ≤ d) (ha : d ≤ a) (hb : ∀ j, 0 ≤ b j) (ht : ∑ j, b j ≤ 1)
    (hF : ∀ j, b j ≠ 0 → (fixed (w j)).card ≤ F) :
    |d + ∑ j, b j * scalar (w j)| ≤ (F + 1 : ℝ) / ((Fintype.card V : ℝ) - 1) + a := by
  let C := (F + 1 : ℝ) / ((Fintype.card V : ℝ) - 1)
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hc : 0 ≤ C := div_nonneg (by positivity) (by linarith)
  have hsum : |∑ j, b j * scalar (w j)| ≤ C := calc
    _ ≤ ∑ j, |b j * scalar (w j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, b j * C := by
      apply sum_le_sum
      intro j _
      by_cases hj : b j = 0
      · simp [hj]
      rw [abs_mul, abs_of_nonneg (hb j)]
      exact mul_le_mul_of_nonneg_left (scalar_le hn _ F (hF j hj)) (hb j)
    _ ≤ C := by rw [← sum_mul]; exact mul_le_of_le_one_left hc ht
  rw [add_comm d]
  exact (abs_add_le _ _).trans (add_le_add hsum ((abs_of_nonneg hd).le.trans ha))

open LowDegree InvariantMixture

/-- For the one-letter kernel used by the entrywise expansion, invariance
lets us replace each permutation by its conjugacy average in every row. -/
theorem kernel_apply (hn : 2 ≤ Fintype.card V)
    (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (hi : ∀ h : Equiv.Perm V, ∀ z t : Tuple V 1,
      kernel d b w (onTuple 1 h z) (onTuple 1 h t) = kernel d b w z t)
    (v : (Fin 1 → V) → ℝ) (hv : (∑ x : V, v (fun _ => x)) = 0) (z : Tuple V 1) :
    (∑ t : Tuple V 1, kernel d b w z t * v t) =
      (d + ∑ j, b j * scalar (w j)) * v z := by
  let f (x : V) := v (fun _ => x)
  have hv' (t : Tuple V 1) : v t = f (t 0) := by
    apply congrArg v
    funext i
    exact congrArg t (Subsingleton.elim _ _)
  let T := (∑ t : Tuple V 1, kernel d b w z t * v t)
  have hr (h : Equiv.Perm V) : T - d * v z =
      ∑ j, b j * f (h.symm (w j (h (z 0)))) := by
    have he (j : Ω) (t : Tuple V 1) :
        onTuple 1 (w j) (onTuple 1 h z) = onTuple 1 h t ↔
          (onTuple 1 h).symm (onTuple 1 (w j) (onTuple 1 h z)) = t :=
      ((onTuple 1 h).symm_apply_eq).symm
    apply sub_eq_iff_eq_add'.mpr
    unfold T
    simp only [← hi h z]
    simp only [kernel, Equiv.apply_eq_iff_eq, he, add_mul, sum_add_distrib,
      sum_mul, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, hv']
    rfl
  have hs := sum_congr (s₁ := univ) rfl (fun h _ => hr h)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at hs
  have hpos : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 := by positivity
  rw [hv' z, ← mixture_eq hn d b w f hv]
  unfold mixture
  rw [← hv' z]
  apply sub_eq_iff_eq_add'.mp
  apply mul_left_cancel₀ hpos
  rw [show (∑ t : Tuple V 1, kernel d b w z t * v t) = T from rfl, hs, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, mean, ← mul_div_assoc, mul_div_cancel₀ _ hpos]

/-- The quadratic bound in exactly the coordinates of InvariantEntries.form_eq. -/
theorem kernel_form_bound (hn : 2 ≤ Fintype.card V)
    (d a : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V) (F : ℕ)
    (hd : 0 ≤ d) (ha : d ≤ a) (hb : ∀ j, 0 ≤ b j) (ht : ∑ j, b j ≤ 1)
    (hF : ∀ j, b j ≠ 0 → (fixed (w j)).card ≤ F)
    (hi : ∀ h : Equiv.Perm V, ∀ z t : Tuple V 1,
      kernel d b w (onTuple 1 h z) (onTuple 1 h t) = kernel d b w z t)
    (v : (Fin 1 → V) → ℝ) (hv : (∑ x : V, v (fun _ => x)) = 0) :
    |∑ z : Tuple V 1, ∑ t : Tuple V 1, kernel d b w z t * (v z * v t)| ≤
      ((F + 1 : ℝ) / ((Fintype.card V : ℝ) - 1) + a) * ∑ z : Tuple V 1, v z ^ 2 := by
  have he (z : Tuple V 1) :
      (∑ t : Tuple V 1, kernel d b w z t * (v z * v t)) =
        (d + ∑ j, b j * scalar (w j)) * v z ^ 2 := by
    simp_rw [mul_left_comm (kernel d b w z _) (v z), ← mul_sum, kernel_apply hn d b w hi v hv]
    ring
  simp only [he, ← mul_sum, abs_mul]
  have hpos : 0 ≤ ∑ z : Tuple V 1, v z ^ 2 := by positivity
  rw [abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right (mixture_scalar_le hn d a b w F hd ha hb ht hF) hpos

end
end SingleLetter

end

-- OnePoint.lean
section

/-! ## The one-point bound (10) for the invariant field of a word ball -/
open Finset LowDegree MatrixTransfer _root_.BabaiDiameter.Complement BoundaryDecay InvariantMixture
namespace OnePoint
noncomputable section

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

/-- The point given by `⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩`. -/
def point (v : V) : Tuple V 1 :=
  ⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩

open WordBall
variable {S : Finset (Equiv.Perm V)} {W m i : ℕ}

/-- The entries of Z_i(P) for one suffix letter, restricted to labels
outside the ordered prefix. -/
def Z (S : Finset (Equiv.Perm V)) (W m : ℕ) (x : Tuple V i)
    (z t : ↥(outside x)) : ℝ :=
  PairKernel.field 1 i (element S W) (images S W m)
    (index x, InvariantEntries.lift x (point z), InvariantEntries.lift x (point t))

end
end OnePoint

end

-- MeanTrace.lean
section

/-! ## Mean squared Frobenius norm in Section 6.1 -/
open Finset LowDegree MatrixTransfer SupersetMap
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W m s : ℕ}

/--
The m given by `ClassField.field s (element S W) (BallMixing.weights (images S W m)
(uniformWeight _))`.
-/
def M (S : Finset (Equiv.Perm V)) (W m s : ℕ) :=
  ClassField.field s (element S W) (BallMixing.weights (images S W m) (uniformWeight _))

theorem nonneg (S : Finset (Equiv.Perm V)) (W m : ℕ)
    (Q : Layer V m) (l : Tuple V m) (b : ↥(ball S W)) :
    0 ≤ BallMixing.weights (images S W m) (uniformWeight _) Q l b := by
  unfold BallMixing.weights uniformWeight
  split <;> positivity

theorem unit (S : Finset (Equiv.Perm V)) (W m : ℕ) (Q : Layer V m) :
    ∑ l, ∑ b, BallMixing.weights (images S W m) (uniformWeight _) Q l b = 1 := by
  rw [sum_comm]
  simp only [BallMixing.weights, sum_ite_eq, mem_univ, ↓reduceIte, uniformWeight_sum]

theorem mean_trace (S : Finset (Equiv.Perm V)) (W m s : ℕ) (hm : m ≤ Fintype.card V)
    {C : ℝ} (h : ∀ Q : Layer V m, (∑ z, M S W m s (Q, z, z)) ≤ C) :
    meanSq (M S W m s) ≤ C := by
  unfold meanSq
  rw [div_le_iff₀ (LayerNorm.count_pos hm), ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _Q : Layer V m, C := by
      apply sum_le_sum
      intro Q _
      rw [Fintype.sum_prod_type]
      apply le_trans _ (h Q)
      simpa only [M, Real.inner_apply, pow_two] using
        ClassField.frob_trace s (element S W) _ (nonneg S W m) (unit S W m) Q
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, card_layer, mul_comm]

/-- The singleton equiv data in the word ball construction. -/
def singletonEquiv (V : Type*) : V ≃ Tuple V 1 where
  toFun := single
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := Function.Embedding.ext fun i =>
    congrArg z (Subsingleton.elim (0 : Fin 1) i)

/-- The sharper bound used in the one-letter application. -/
theorem single_bound {F : ℕ} (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hn : 1 < Fintype.card V) (hm : m ≤ Fintype.card V)
    (hF : ∀ g ∈ ball S (2 * W), g ≠ 1 → (BoundaryDecay.fixed g).card ≤ F) :
    meanSq (M S W m 1) ≤ (F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W) := by
  refine mean_trace S W m 1 hm ?_
  intro Q
  rw [← Equiv.sum_comp (singletonEquiv V) (fun z => M S W m 1 (Q, z, z))]
  exact trace_le Q hs hn hF

end
end WordBall

end

-- SectionEight.lean
section

/-! ## The harmonic block estimate with the constants of Section 8 -/
open Finset LowDegree MatrixTransfer PrefixMixing
namespace WordBall
noncomputable section

/-- The eta given by `1 / 10 ^ 12`. -/
def eta : ℝ := 1 / 10 ^ 12
/-- The alpha given by `eta / 10 ^ 5`. -/
def alpha : ℝ := eta / 10 ^ 5

theorem large (n D : ℕ) (hn : 9 ≤ n)
    (hD : (D : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000)) : 3 * D ≤ n := by
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (D : ℝ) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact hD.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hs : (3 : ℝ) ≤ Real.sqrt n := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hu : 3 * (D : ℝ) ≤ n :=
    (mul_le_mul hs hle (by positivity) (by positivity)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  exact_mod_cast hu

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W i s D : ℕ}

/-- Proposition 9 through (14). The accuracy assumption is total variation
on D-tuples. No matrix or quotient estimate is a hypothesis. -/
theorem equation_fourteen (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    {J : ℕ} (hn : 9 ≤ Fintype.card V)
    (hD : (100 / alpha) * Real.log (Fintype.card V) ≤ D)
    (hJ : D < J) (hJ₁ : (J : ℝ) ≤ (1 + alpha / 1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - eta) * exponent S W) (hJ₃ : (J : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) /
      1000))
    (hi : i ≤ J)
    (hs : ⌊alpha * D / Real.log (Fintype.card V)⌋₊ ≤ s)
    (hs' : s ≤ 2 * ⌊alpha * D / Real.log (Fintype.card V)⌋₊)
    (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g)
    (hmix : Accuracy.Accurate D σ)
    {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z)
    (hprob : (∑ x, ∑ z, μ x z) = 1) :
    let q := ⌈100000 * Real.log (Fintype.card V)⌉₊
    (∑ x, ∑ z, μ x z * |((experiment S W i s σ hσ hone).step ^[q] f) x z|) ≤
      tv μ + Real.exp (-50 * (alpha * D)) := by
  have ha : 0 < alpha := by norm_num [alpha, eta]
  have hn' : (9 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log (Fintype.card V) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  have hd : 100 * Real.log (Fintype.card V) ≤ alpha * D := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha] at hD
    rwa [mul_comm alpha]
  have hlarge := large _ D hn ((Nat.cast_le.mpr hJ.le).trans hJ₃)
  exact block_estimate hsymm h eta alpha ha (by norm_num [alpha, eta]) (by norm_num [eta])
    (by omega) hlog hlarge hd hJ.le hJ₁ hJ₂ hi hs hs' σ hσ hone hinv hmix hf hf1 μ hμ hprob

end
end WordBall

end

-- OnePointMixing.lean
section

/-! ## The sharper one-letter application

For one additional coordinate the trace bound is useful even when
a nonidentity quotient may fix more than half of the complement.
-/
open Finset LowDegree MatrixTransfer BoundaryDecay SupersetMap PrefixMixing
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W i m F D : ℕ}

/-- If |B_W| > n^m then two distinct elements agree on any prescribed
m-set. Consequently the natural subtraction F-i in (10) is exact. -/
theorem le_fixed_cap (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2 * W), g ≠ 1 → (fixed g).card ≤ F)
    (hn : 1 < Fintype.card V) (hm : m ≤ Fintype.card V) (hT : (m : ℝ) < exponent S W) :
    m ≤ F := by
  have hn' : (1 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hp := Real.rpow_lt_rpow_of_exponent_lt hn' hT
  have hB : 0 < (ball S W).card := card_pos.mpr ⟨1, one_mem S W⟩
  rw [Real.rpow_natCast, exponent, Real.rpow_def_of_pos (by positivity),
    mul_div_cancel₀ _ (Real.log_pos hn').ne', Real.exp_log (by positivity)] at hp
  have hc : (Fintype.card V).descFactorial m < (ball S W).card :=
    (Nat.descFactorial_le_pow _ _).trans_lt (by exact_mod_cast hp)
  obtain ⟨Q, hQ⟩ := powersetCard_nonempty.mpr (show m ≤ (univ : Finset V).card by simpa)
  let P : Layer V m := ⟨Q, (mem_powersetCard.mp hQ).2⟩
  have hni : ¬ Function.Injective (images S W m P) := by
    intro hi
    have he := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_coe, label_card] at he
    exact hc.not_ge he
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  have hsub : P.val ⊆ RestrictedQuotient.agreements a.val b.val :=
    fun v hv => RestrictedQuotient.mem_agreements.mpr ((label_iff P a b).mp hab v hv)
  have he := card_le_card hsub
  rw [P.property, agreements_eq] at he
  exact he.trans (hF _ (quotient_mem hs a.property b.property)
    (fun h => hne (Subtype.ext (inv_mul_eq_one.mp h).symm)))

/-- The numerical single rate used in the word ball estimate. -/
def singleRate (S : Finset (Equiv.Perm V)) (W m i F : ℕ) :=
  (((F-i : ℕ) : ℝ) + 1) / (((Fintype.card V - i : ℕ) : ℝ) - 1)
    + (Fintype.card V : ℝ) ^ ((m : ℝ) - exponent S W)

/-- Equation (10) in the form consumed by the conditional walk. -/
theorem single_form (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2 * W), g ≠ 1 → (fixed g).card ≤ F)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V - i)
    (x : Tuple V i) (v : (Fin 1 → V) → ℝ) (hv : harmonic prefixRow x v) :
    form (block (relabel i (uniformWeight _) (M S W m 1)) (index x)) v ≤
      singleRate S W m i F * PrefixMixing.sq v := by
  have hc : 2 ≤ Fintype.card ↥(Complement.outside x) := by rw [Complement.card]; exact hn
  have hf : (∑ z : ↥(Complement.outside x), Complement.restrict x v (fun _ => z)) = 0 := by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ↥(Complement.outside x))
    have hu (z : ↥(Complement.outside x)) :
        Function.update (fun _ : Fin 1 => a) 0 z = (fun _ => z) := by
      funext j
      rw [Subsingleton.elim j 0, Function.update_self]
    simpa only [hu] using Complement.harmonic hv 0 (fun _ => a)
  have hk (u : Equiv.Perm ↥(Complement.outside x)) (z t : Tuple ↥(Complement.outside x) 1) :
      InvariantMixture.kernel (PairWeights.diag (images S W m) x)
        (PairWeights.mass (images S W m) x) (PairKernel.quotient (element S W) x)
        (onTuple 1 u z) (onTuple 1 u t) =
      InvariantMixture.kernel (PairWeights.diag (images S W m) x)
        (PairWeights.mass (images S W m) x) (PairKernel.quotient (element S W) x) z t := by
    rw [← entries,← entries]
    exact InvariantEntries.invariant (M S W m 1) x u z t
  have h := SingleLetter.kernel_form_bound hc _ _ _ _ (F-i)
    (PairWeights.diag_nonneg (images S W m) x) (identity_bound S W hi hm (by omega) x)
    (PairWeights.nonneg _ _) (PairWeights.total hi hm _ x)
    (fixed_le hs hF x) hk (Complement.restrict x v) hf
  rw [Complement.card, Complement.sq_eq hv] at h
  rw [InvariantEntries.form_eq _ x v hv]
  change (∑ z, ∑ t, PairKernel.field 1 i (element S W) (images S W m)
      (index x, InvariantEntries.lift x z, InvariantEntries.lift x t) *
      (Complement.restrict x v z * Complement.restrict x v t)) ≤ _
  simp only [entries]
  exact (le_abs_self _).trans h

end
end WordBall

end

-- Law.lean
section

/-!
# Laws on permutations

The expectation convention follows the order of the steps. In p.thenP q
the first permutation is drawn from p, so that the product acting on the
tuple is h * g with g drawn from p and h drawn from q.
-/

namespace Law
open Finset LowDegree
noncomputable section

/-- The g given by `Equiv.Perm V`. -/
abbrev G (V : Type*) := Equiv.Perm V

/-- The probability data used by `Law`, carrying `w`, `nonneg`, `total`. -/
structure Prob (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The `w` component of `Prob`, of type `Equiv.Perm V → ℝ`. -/
  w : Equiv.Perm V → ℝ
  nonneg : ∀ g, 0 ≤ w g
  total : ∑ g, w g = 1

namespace Prob
variable {V : Type*} [Fintype V] [DecidableEq V]
    {p q : Prob V} {S : Finset (Equiv.Perm V)} {R T i k : ℕ} {e : ℝ}

/-- The sum over `g` of `p.w g * f g`. -/
def E (p : Prob V) (f : Equiv.Perm V → ℝ) : ℝ := ∑ g, p.w g * f g

/-- The unif data in the probability construction. -/
def unif (V : Type*) [Fintype V] [DecidableEq V] : Prob V where
  w := uniformWeight _
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := uniformWeight_sum

/-- The uniform condition `∀ g, p.w g ≠ 0 → g ∈ WordBall.ball S R`. -/
def Supported (p : Prob V) (S : Finset (Equiv.Perm V)) (R : ℕ) : Prop :=
  ∀ g, p.w g ≠ 0 → g ∈ WordBall.ball S R

/-- The uniform condition on err used in the probability argument. -/
def Err (p : Prob V) (k : ℕ) (e : ℝ) : Prop :=
  ∀ x : Tuple V k, ∀ f : Tuple V k → ℝ, (∀ y, |f y| ≤ 1) →
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x))| ≤ e

@[ext] theorem ext (h : ∀ g, p.w g = q.w g) : p = q := by
  cases p
  cases q
  congr
  exact funext h

theorem E_const (p : Prob V) (c : ℝ) : p.E (fun _ => c) = c := by
  rw [E, ← sum_mul, p.total, one_mul]

theorem E_sub (p : Prob V) (f g : Equiv.Perm V → ℝ) :
    p.E (fun h => f h - g h) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_mul (p : Prob V) (c : ℝ) (f : Equiv.Perm V → ℝ) :
    p.E (fun h => c * f h) = c * p.E f := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun h _ => mul_left_comm _ _ _

theorem abs_E_le (p : Prob V) (f : Equiv.Perm V → ℝ) {a : ℝ}
    (hf : ∀ g, |f g| ≤ a) : |p.E f| ≤ a := by
  unfold E
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (p.E_const a).le
  refine sum_le_sum fun g _ => ?_
  rw [abs_mul, abs_of_nonneg (p.nonneg g)]
  exact mul_le_mul_of_nonneg_left (hf g) (p.nonneg g)

/-- The sum defining the then p in the probability calculation. -/
def thenP (p q : Prob V) : Prob V where
  w k := ∑ h, q.w h * p.w (h⁻¹ * k)
  nonneg _ := sum_nonneg fun h _ => mul_nonneg (q.nonneg h) (p.nonneg _)
  total := by
    rw [sum_comm]
    have hsum (h : Equiv.Perm V) : ∑ k, p.w (h⁻¹ * k) = 1 :=
      (Equiv.sum_comp (Equiv.mulLeft h⁻¹) p.w).trans p.total
    simp only [← mul_sum, hsum, mul_one, q.total]

theorem E_thenP (p q : Prob V) (f : Equiv.Perm V → ℝ) :
    (p.thenP q).E f = p.E (fun g => q.E (fun h => f (h * g))) := by
  simp only [E, thenP, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun g h =>
    p.w g * (q.w h * f (h * g)))]
  refine sum_congr rfl fun h _ => ?_
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro g
  change p.w g * (q.w h * f (h * g)) = q.w h * p.w (h⁻¹ * (h * g)) * f (h * g)
  rw [inv_mul_cancel_left]
  ac_rfl

theorem unif_thenP (p : Prob V) : (unif V).thenP p = unif V := by
  apply ext
  intro g
  simp only [thenP, unif, uniformWeight, ← sum_mul, p.total, one_mul]

theorem Supported.thenP (hp : p.Supported S R) (hq : q.Supported S T) :
    (p.thenP q).Supported S (R + T) := by
  intro k hk
  by_contra h
  apply hk
  refine sum_eq_zero fun b _ => ?_
  by_cases hb : q.w b = 0
  · rw [hb, zero_mul]
  by_cases ha : p.w (b⁻¹ * k) = 0
  · rw [ha, mul_zero]
  have hm := WordBall.mul_mem (hq b hb) (hp _ ha)
  rw [mul_inv_cancel_left, Nat.add_comm] at hm
  exact (h hm).elim

theorem Err.thenP (hp : p.Err k e) (q : Prob V) : (p.thenP q).Err k e := by
  intro x f hf
  rw [← unif_thenP q, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact hp x (fun y => q.E (fun h => f (onTuple k h y)))
    (fun _ => q.abs_E_le _ (fun _ => hf _))

theorem Err.mono (hp : p.Err k e) (hk : i ≤ k) (hn : k ≤ Fintype.card V) :
    p.Err i e := by
  intro x f hf
  let inc : Fin i ↪ Fin k :=
    ⟨fun a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩, fun _ _ h => Fin.ext (congrArg (fun t : Fin k
      => t.val) h)⟩
  obtain ⟨y⟩ : Nonempty (Tuple V k) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hn)
  obtain ⟨b, hb⟩ := ExtendTuples.extend (inc.trans y) x
  let z := onTuple k b y
  have he (g : Equiv.Perm V) : inc.trans (onTuple k g z) = onTuple i g x :=
    Function.Embedding.ext fun a => congrArg g (hb a)
  have h := hp z (fun t => f (inc.trans t)) (fun _ => hf _)
  simpa only [he] using h

end Prob
end
end Law

end

-- LawMix.lean
section

/-!
# Tuple discrepancy and amplification

The supremum over tests bounded by one equals the sum of the absolute
coordinate errors. We work directly with the tests to multiply errors
of independent steps, then use the inverse law for symmetry.
-/

namespace Law.Prob
open Finset LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {p q : Prob V} {S : Finset (Equiv.Perm V)} {R k : ℕ} {e d : ℝ}

/-- The distribution of the image of a tuple. -/
def imageMass (p : Prob V) (x y : Tuple V k) : ℝ :=
  ∑ g, if onTuple k g x = y then p.w g else 0

theorem E_image (p : Prob V) (x : Tuple V k) (f : Tuple V k → ℝ) :
    p.E (fun g => f (onTuple k g x)) = ∑ y, p.imageMass x y * f y := by
  simp only [imageMass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, E]

theorem E_unif (x : Tuple V k) (f : Tuple V k → ℝ) :
    (unif V).E (fun g => f (onTuple k g x)) =
      ∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y := by
  have hu := Conjugation.sum_balanced (Conjugation.image_balanced x) f
  have hG : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [E, unif, uniformWeight, ← mul_sum]
  change (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
    (∑ g, f (Conjugation.imageTuple x g)) = _
  rw [hu, inv_mul_cancel_left₀ hG, div_eq_inv_mul]

theorem E_diff (p : Prob V) (x : Tuple V k) (f : Tuple V k → ℝ) :
    p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x)) =
    ∑ y, (p.imageMass x y - (Fintype.card (Tuple V k) : ℝ)⁻¹) * f y := by
  rw [E_image, E_unif, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ => (sub_mul _ _ _).symm

theorem err_iff (p : Prob V) (k : ℕ) (e : ℝ) :
    p.Err k e ↔ ∀ x : Tuple V k,
      (∑ y : Tuple V k, |(∑ g : Equiv.Perm V, if onTuple k g x = y then p.w g else 0) -
        (Fintype.card (Tuple V k) : ℝ)⁻¹|) ≤ e := by
  constructor
  · intro hp x
    let r (y : Tuple V k) := p.imageMass x y - (Fintype.card (Tuple V k) : ℝ)⁻¹
    let f (y : Tuple V k) : ℝ := if 0 ≤ r y then 1 else -1
    have hf (y : Tuple V k) : |f y| ≤ 1 := by unfold f; split <;> simp
    have hr (y : Tuple V k) : r y * f y = |r y| := by
      unfold f
      split
      · rename_i hy
        rw [abs_of_nonneg hy, mul_one]
      · rename_i hy
        rw [abs_of_neg (lt_of_not_ge hy), mul_neg_one]
    have h := hp x f hf
    rw [E_diff] at h
    change |∑ y, r y * f y| ≤ e at h
    simp only [hr] at h
    exact (le_abs_self _).trans h
  · intro hp x f hf
    rw [E_diff]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hp x))
    refine sum_le_sum fun y _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf y)

/-- Rescale a bounded test. The case of a zero bound needs no division. -/
theorem Err.scaled (hp : p.Err k e) (hd : 0 ≤ d) (x : Tuple V k)
    (f : Tuple V k → ℝ) (hf : ∀ y, |f y| ≤ d) :
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x))| ≤ e * d := by
  rcases hd.eq_or_lt with hd | hd
  · subst d
    have hz (y) : f y = 0 := abs_eq_zero.mp (le_antisymm (hf y) (abs_nonneg _))
    simp only [hz, E_const, sub_self, abs_zero, mul_zero, le_rfl]
  · have hf' (y) : |f y / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
      exact hf y
    have h := hp x (fun y => f y / d) hf'
    simp only [E, ← mul_div_assoc, ← sum_div, ← sub_div, abs_div, abs_of_pos hd] at h
    exact (div_le_iff₀ hd).mp h

/-- The uniform expectation on tuples is independent of the starting
point. Subtracting it from the second test leaves a function bounded by d. -/
theorem Err.mul (hp : p.Err k e) (hq : q.Err k d) (hd : 0 ≤ d) :
    (p.thenP q).Err k (e * d) := by
  intro x f hf
  let c := ∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y
  let F (y : Tuple V k) := q.E (fun h => f (onTuple k h y))
  have hF (y) : |F y - c| ≤ d := by
    have h := hq y f hf
    rw [E_unif] at h
    exact h
  have h := hp.scaled hd x (fun y => F y - c) hF
  rw [E_sub, E_sub, E_const, E_const, sub_sub_sub_cancel_right] at h
  rw [← unif_thenP q, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact h

/--
The reverse given by `p.w g⁻¹ nonneg _ := p.nonneg _ total := (Equiv.sum_comp (Equiv.inv _)
p.w).trans p.total`.
-/
def reverse (p : Prob V) : Prob V where
  w g := p.w g⁻¹
  nonneg _ := p.nonneg _
  total := (Equiv.sum_comp (Equiv.inv _) p.w).trans p.total

theorem Supported.reverse (hp : p.Supported S R) (hs : ∀ g ∈ S, g⁻¹ ∈ S) :
    p.reverse.Supported S R := by
  intro g hg
  simpa only [inv_inv] using WordBall.inv_mem hs (hp g⁻¹ hg)

theorem thenP_reverse (p : Prob V) (g : Equiv.Perm V) :
    (p.thenP p.reverse).w g⁻¹ = (p.thenP p.reverse).w g := by
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  change p.w h⁻¹ * p.w (h⁻¹ * g⁻¹) =
    p.w (g * h)⁻¹ * p.w ((g * h)⁻¹ * g)
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, mul_comm]

theorem copies (hp : p.Err k e) (he : 0 ≤ e) (hb : p.Supported S R) (l : ℕ) :
    ∃ q : Prob V, q.Err k (e ^ (l + 1)) ∧ q.Supported S ((l + 1) * R) := by
  induction l with
  | zero =>
    rw [zero_add, pow_one, one_mul]
    exact ⟨p, hp, hb⟩
  | succ l ih =>
    obtain ⟨q, hq, hbq⟩ := ih
    rw [pow_succ, Nat.succ_mul]
    exact ⟨q.thenP p, hq.mul hp he, hbq.thenP hb⟩

/-- Take l independent steps and then the inverse of a second,
independent copy of the product. The latter makes the law symmetric
and preserves the first product's error bound. -/
theorem amplify (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Err k e) (he : 0 ≤ e)
    (hb : p.Supported S R) (l : ℕ) (hl : 1 ≤ l) :
    ∃ q : Prob V, q.Err k (e ^ l) ∧ q.Supported S (2 * l * R) ∧ ∀ g, q.w g⁻¹ = q.w g := by
  have h := copies hp he hb (l-1)
  rw [Nat.sub_add_cancel hl] at h
  obtain ⟨q, hq, hbq⟩ := h
  rw [two_mul, add_mul]
  exact ⟨q.thenP q.reverse, hq.thenP _, hbq.thenP (hbq.reverse hs), thenP_reverse q⟩

end
end Law.Prob

end

-- Iteration.lean
section

/-!
# Numerical iteration in Proposition 9

The recurrence uses the sum over subsets in (15) and includes
the factor two in the initial error. We count
the final, possibly shorter, step with the same cost as a full step.
-/

namespace Iteration
open WordBall
noncomputable section

/-- The err data in the iteration construction. -/
def err (t : ℕ) (A : ℝ) (D : ℕ) : ℕ → ℝ
  | 0 => 2 * Real.exp (-10 * D)
  | b + 1 => 4 * (3 : ℝ) ^ (2 * t) * (err t A D b + Real.exp (-50 * A))

lemma factor_le (t : ℕ) :
    4 * (3 : ℝ) ^ (2 * t) ≤ Real.exp 1 ^ (4 * t + 2) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ 4 * ((2 : ℝ) ^ 2) ^ (2 * t) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    _ = (2 : ℝ) ^ (4 * t + 2) := by
      rw [← pow_mul, show 4 * t + 2 = 2 + 2 * (2 * t) by omega, pow_add]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) htwo _

theorem err_nonneg (t : ℕ) (A : ℝ) (D b : ℕ) : 0 ≤ err t A D b := by
  induction b with
  | zero => rw [err]; positivity
  | succ b ih => rw [err]; positivity

/-- One step increases the logarithm of the error bound by at most 7t.
This includes adding the error of the harmonic terms at that step. -/
theorem err_bound (t : ℕ) (A : ℝ) (D b : ℕ) (ht : 1 ≤ t) (hD : 5 * A ≤ D) :
    err t A D b ≤ Real.exp (1 + 7 * ((b : ℝ) * t) - 50 * A) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  induction b with
  | zero =>
    rw [err]
    calc
      _ ≤ Real.exp 1 * Real.exp (-10 * D) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_zero]; linarith
  | succ b ih =>
    let X := 1 + 7 * ((b : ℝ) * t) - 50 * A
    have hx : Real.exp (-50 * A) ≤ Real.exp X := by
      rw [Real.exp_le_exp]
      unfold X
      linarith [show 0 ≤ (b : ℝ) * t by positivity]
    have hsum : err t A D b + Real.exp (-50 * A) ≤ Real.exp 1 * Real.exp X := by
      refine (add_le_add ih hx).trans ?_
      change Real.exp X + Real.exp X ≤ _
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    rw [err]
    calc
      _ ≤ Real.exp 1 ^ (4 * t + 2) * (Real.exp 1 * Real.exp X) :=
        mul_le_mul (factor_le t) hsum
          (add_nonneg (err_nonneg _ _ _ _) (Real.exp_pos _).le) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        unfold X
        push_cast
        linarith

/-- The error before taking independent products is at most exp (−20A). -/
theorem err_small (t : ℕ) (A : ℝ) (D b : ℕ) (ht : 1 ≤ t) (hA : 1 ≤ A)
    (hD : 5 * A ≤ D) (hb : (b : ℝ) * t ≤ 2 * A) :
    err t A D b ≤ Real.exp (-20 * A) := by
  exact (err_bound t A D b ht hD).trans (Real.exp_le_exp.mpr (by linarith))

theorem amplify (t : ℕ) (A : ℝ) (D b l J : ℕ) (ht : 1 ≤ t) (hA : 1 ≤ A)
    (hD : 5 * A ≤ D) (hb : (b : ℝ) * t ≤ 2 * A) (hl : (J : ℝ) ≤ 2 * (l * A)) :
    (err t A D b) ^ l ≤ Real.exp (-10 * J) := by
  refine (pow_le_pow_left₀ (err_nonneg _ _ _ _) (err_small t A D b ht hA hD hb) l).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  linarith

/-- The least number of blocks needed to reach J. -/
def count (D J t : ℕ) := ⌈((J : ℝ) - D) / t⌉₊

theorem count_le_iff (D J t b : ℕ) (ht : 1 ≤ t) :
    count D J t ≤ b ↔ J ≤ D + b * t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [count, Nat.ceil_le, div_le_iff₀ ht', sub_le_iff_le_add, add_comm (_ * _)]
  norm_cast

/-- The last block adds less than t unused places. -/
theorem count_mul_lt (D J t : ℕ) (hJ : D < J) (ht : 1 ≤ t) :
    (count D J t : ℝ) * t < (J : ℝ) - D + t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hj : (D : ℝ) < J := by exact_mod_cast hJ
  have h := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hj.le) ht'.le)
  have he := mul_lt_mul_of_pos_right h ht'
  rw [add_mul, div_mul_cancel₀ _ ht'.ne', one_mul] at he
  exact he

theorem count_bounds (D J t : ℕ) (A L : ℝ) (hJ : D < J)
    (hd : (J : ℝ) ≤ D + A / 1000) (ht : 1 ≤ t) (htu : (t : ℝ) ≤ A)
    (htl : A ≤ 2 * t * L) :
    (count D J t : ℝ) * t ≤ 2 * A ∧ (count D J t : ℝ) ≤ 4 * L := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hb : (count D J t : ℝ) * t ≤ 2 * A := by
    linarith [count_mul_lt D J t hJ ht]
  refine ⟨hb, (mul_le_mul_iff_left₀ ht').mp ?_⟩
  linarith

/-- Bounds on the floor t used both in the recurrence and in the count. -/
theorem block_size (A L : ℝ) (hL : 1 ≤ L) (hA : 100 * L ≤ A) :
    1 ≤ ⌊A / L⌋₊ ∧ (⌊A / L⌋₊ : ℝ) ≤ A ∧ A ≤ 2 * (⌊A / L⌋₊ : ℝ) * L := by
  let t := ⌊A / L⌋₊
  have hpos : 0 < L := by linarith
  have ht₁ : (t : ℝ) * L ≤ A :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg (by linarith) hpos.le))
  have ht₂ : A < ((t : ℝ) + 1) * L :=
    (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  have ht : 1 ≤ t := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.cast_zero] at ht₂
    linarith
  exact ⟨ht, (le_mul_of_one_le_right (by positivity) hL).trans ht₁, by
    change A ≤ 2 * (t : ℝ) * L
    linarith⟩

theorem log_bounds (n D : ℕ) (hn : 9 ≤ n)
    (hD : 100 / alpha * Real.log n ≤ D) :
    1 ≤ Real.log n ∧ 100 * Real.log n ≤ alpha * D := by
  have ha : 0 < alpha := by norm_num [alpha, eta]
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  refine ⟨hlog, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ ha] at hD
  rwa [mul_comm alpha]

/-- The condition on J leaves enough points for every prefix of size at
most J in the decomposition on 2t positions. -/
theorem room (n J t : ℕ) (hn : 9 ≤ n) (ht : 1 ≤ t) (htJ : 8 * t ≤ J)
    (hJ : (J : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000)) : 16 * t ^ 2 + J ≤ n := by
  have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (J : ℝ) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact hJ.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hj₂ : J ^ 2 ≤ n := by
    have hh := (Real.le_sqrt (by positivity : 0 ≤ (J : ℝ))
      (by positivity : 0 ≤ (n : ℝ))).mp hx
    exact_mod_cast hh
  have ht₂ : (8 * t) ^ 2 ≤ J ^ 2 := Nat.pow_le_pow_left htJ 2
  have hj₁ : 2 * J ≤ J ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right J (by omega)
  rw [mul_pow] at ht₂
  norm_num at ht₂
  omega

theorem radius (b l q : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hb : (b : ℝ) ≤ 4 * L) (hl : (l : ℝ) ≤ 10 ^ 18)
    (hq : (q : ℝ) ≤ 100001 * L) :
    (2 * l * (1 + 2 * b * q) : ℝ) ≤ 10 ^ 30 * L ^ 2 := by
  have hL₂ : 1 ≤ L ^ 2 := by nlinarith
  have hq' : (b : ℝ) * q ≤ (4 * L) * (100001 * L) :=
    mul_le_mul hb hq (by positivity) (by linarith)
  calc
    _ ≤ 2 * (10 : ℝ) ^ 18 * (1 + 2 * (b : ℝ) * (q : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num))
        (by positivity)
    _ ≤ _ := by linarith only [hL₂, hq']

theorem bounds (n D J : ℕ) (hn : 9 ≤ n) (hD : 100 / alpha * Real.log n ≤ D)
    (hJ : D < J) (hJ₁ : (J : ℝ) ≤ (1 + alpha / 1000) * D)
    (hJ₃ : (J : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000)) :
    let t := ⌊alpha * D / Real.log n⌋₊
    let q := ⌈100000 * Real.log n⌉₊
    ∃ b l : ℕ, D + b * t ≥ J ∧ 2 * t ≤ D ∧ 16 * t ^ 2 + J ≤ n ∧ 1 ≤ l ∧
      (2 * l * (1 + 2 * b * q) : ℝ) ≤ 10 ^ 30 * (Real.log n) ^ 2 ∧
      (err t (alpha * D) D b) ^ l ≤ Real.exp (-10 * J) := by
  intro t q
  obtain ⟨hL, hA⟩ := log_bounds n D hn hD
  obtain ⟨ht, hu, hd⟩ := block_size _ _ hL hA
  let b := count D J t
  let l := ⌈2 / alpha⌉₊
  have h₁ : 1 ≤ alpha * D := by linarith only [hL, hA]
  have h₂ : 8 * (alpha * D) ≤ (D : ℝ) := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by norm_num [alpha, eta])
  have h₃ : (J : ℝ) ≤ D + alpha * D / 1000 := by linarith only [hJ₁]
  have htD : 8 * t ≤ D := by
    have hu' : (t : ℝ) ≤ alpha * D := hu
    have hh : 8 * (t : ℝ) ≤ D := by linarith only [h₂, hu']
    exact_mod_cast hh
  have ha : 0 < alpha := by norm_num [alpha, eta]
  have hl : 2 ≤ (l : ℝ) * alpha := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hl₁ : 1 ≤ l := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.cast_zero, zero_mul] at hl
    norm_num at hl
  have hl₂ : (l : ℝ) ≤ 10 ^ 18 := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ 2 / alpha by positivity)).le.trans ?_
    norm_num [alpha, eta]
  have hq : (q : ℝ) ≤ 100001 * Real.log n := by
    have hh : 0 ≤ 100000 * Real.log n := by linarith only [hL]
    refine (Nat.ceil_lt_add_one hh).le.trans ?_
    linarith only [hL]
  obtain ⟨hb₁, hb₂⟩ := count_bounds D J t _ _ hJ h₃ ht hu hd
  refine ⟨b, l, (count_le_iff D J t b ht).mp le_rfl, by omega,
    room n J t hn ht (by omega) hJ₃, hl₁, radius b l q _ hL hb₂ hl₂ hq, ?_⟩
  apply amplify t _ D b l J ht h₁ (by linarith only [h₁, h₂]) hb₁
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg D)]

end
end Iteration

end

-- IterateLaw.lean
section

/-!
# Iteration of the extension step

After r blocks the length of the tuple is min (D + rt) J. Once J has
been reached, the same law works for every larger budget of blocks.
-/

open Law LowDegree Finset

namespace WordBall

theorem ball_mono {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {R T : ℕ} (h : R ≤ T) : ball S R ⊆ ball S T := by
  intro g hg
  obtain ⟨l, hs, hr, he⟩ := mem_ball.mp hg
  exact mem_ball.mpr ⟨l, hs, hr.trans h, he⟩

end WordBall

namespace Iteration

theorem err_le_succ (t : ℕ) (A : ℝ) (D b : ℕ) :
    err t A D b ≤ err t A D (b + 1) := by
  rw [err]
  have h : 0 ≤ Real.exp (-50 * A) := (Real.exp_pos _).le
  exact (le_add_of_nonneg_right h).trans
    (le_mul_of_one_le_left (add_nonneg (err_nonneg _ _ _ _) h)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))

theorem grow {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W q J D t : ℕ} (A : ℝ) (hJ : D < J) (p : Prob V)
    (hp : p.Err D (2 * Real.exp (-10 * D))) (hs : p.Supported S W)
    (step : ∀ (k : ℕ) (e : ℝ) (v : Prob V) (R : ℕ),
      D ≤ k → k < J → 0 ≤ e → v.Err k e → v.Supported S R →
      ∃ u : Prob V, u.Err (min (k + t) J) (4 * (3 : ℝ) ^ (2 * t) * (e + Real.exp (-50 * A))) ∧
        u.Supported S (R + 2 * q * W))
    (b : ℕ) (hb : D + b * t ≥ J) :
    ∃ u : Prob V, u.Err J (err t A D b) ∧ u.Supported S ((1 + 2 * b * q) * W) := by
  have laws (r : ℕ) : ∃ u : Prob V,
      u.Err (min (D + r * t) J) (err t A D r) ∧ u.Supported S ((1 + 2 * r * q) * W) := by
    induction r with
    | zero =>
      refine ⟨p, ?_, ?_⟩
      · simpa only [zero_mul, add_zero, min_eq_left hJ.le, err] using hp
      · simpa using hs
    | succ r ih =>
      obtain ⟨v, hv, hR⟩ := ih
      rw [Nat.succ_mul, ← Nat.add_assoc D,
        show (1 + 2 * (r + 1) * q) * W = (1 + 2 * r * q) * W + 2 * q * W by ring]
      by_cases hk : D + r * t < J
      · rw [min_eq_left hk.le] at hv
        rw [err]
        exact step _ _ v _ (Nat.le_add_right _ _) hk (err_nonneg _ _ _ _) hv hR
      · rw [min_eq_right (le_of_not_gt hk)] at hv
        rw [min_eq_right (show J ≤ D + r * t + t by omega)]
        refine ⟨v, ?_, ?_⟩
        · exact fun x f hf => (hv x f hf).trans (err_le_succ t A D r)
        · exact fun g hg => WordBall.ball_mono (Nat.le_add_right _ _) (hR g hg)
  simpa only [min_eq_right hb] using laws b

end Iteration

end

-- MaskedInverse.lean
section

/-! ## Inverting the masked average in the decomposition of bounded tests

Use the full Cartesian power as the domain. A collision can only occur
at one of r² pairs of positions. No independence between pairs is needed.
-/
open Finset HarmonicSwap
namespace MaskedInverse
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}

/-- The filtered set `univ.filter (fun i => ∀ j, z i ≠ y j)` used by `MaskedInverse`. -/
def safe (z y : Fin r → α) := univ.filter (fun i => ∀ j, z i ≠ y j)

/-- The sum over `i` of `∑ j, if y j = z i then (1 : ℝ) else 0`. -/
def hits (z : Fin r → α) (y : Fin r ↪ α) : ℝ :=
  ∑ i, ∑ j, if y j = z i then (1 : ℝ) else 0

theorem hit_count (z : Fin r → α) :
    ∑ y, hits z y = (r : ℝ) ^ 2 *
      ((Fintype.card (Fin r ↪ α) : ℝ) * (1 / Fintype.card α)) := by
  have he (i j : Fin r) :
      (∑ y : Fin r ↪ α, if y j = z i then (1 : ℝ) else 0) =
      (Fintype.card (Fin r ↪ α) : ℝ) * (1 / Fintype.card α) := by
    have hb : Conjugation.Balanced (fun y : Fin r ↪ α => y j) := by
      intro a b
      let p := Equiv.swap a b
      refine ⟨LowDegree.onTuple r p, fun y => ?_⟩
      change y j = a ↔ p (y j) = b
      rw [← p.injective.eq_iff (a := y j) (b := a), show p a = b by simp [p]]
    simpa using Conjugation.sum_balanced hb (fun t => if t = z i then (1 : ℝ) else 0)
  unfold hits
  rw [sum_comm]
  have ht (i : Fin r) :
      (∑ y : Fin r ↪ α, ∑ j, if y j = z i then (1 : ℝ) else 0) =
        (r : ℝ) * ((Fintype.card (Fin r ↪ α) : ℝ) * (1 / Fintype.card α)) := by
    rw [sum_comm]
    simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc]

theorem hit_small (hs : 4 * r ^ 2 ≤ Fintype.card α) (z : Fin r → α) :
    4 * ∑ y, hits z y ≤ (Fintype.card (Fin r ↪ α) : ℝ) := by
  rw [hit_count]
  by_cases hn : Fintype.card α = 0
  · simp [hn]
  have hh : 4 * (r : ℝ) ^ 2 ≤ Fintype.card α := by exact_mod_cast hs
  calc
    _ = 4 * (r : ℝ) ^ 2 / Fintype.card α * Fintype.card (Fin r ↪ α) := by ring
    _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one (by positivity)).mpr hh)

/-- The numerical d used in the masked inverse estimate. -/
def D (α : Type*) [Fintype α] [DecidableEq α] (r : ℕ) :
    ((Fin r → α) → ℝ) →ₗ[ℝ] ((Fin r → α) → ℝ) where
  toFun f z := (∑ y : Fin r ↪ α, f (mix z y (safe z y))) / (Fintype.card (Fin r ↪ α) : ℝ)
  map_add' f g := by ext z; simp [sum_add_distrib, add_div]
  map_smul' a f := by ext z; simp [← mul_sum, mul_div_assoc]

theorem bound (hs : 4 * r ^ 2 ≤ Fintype.card α) (f : (Fin r → α) → ℝ)
    {b : ℝ} (hf : ∀ z, |D α r f z| ≤ b) (x : Fin r → α) : |f x| ≤ 2 * b := by
  obtain ⟨z, _, hz⟩ := exists_max_image (univ : Finset (Fin r → α)) (fun y => |f y|)
    ⟨x, mem_univ _⟩
  have h (w : Fin r → α) := hz w (mem_univ _)
  let n : ℝ := Fintype.card (Fin r ↪ α)
  have hn : 0 < n := by
    apply Nat.cast_pos.mpr
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_pos]
    nlinarith
  have hdiff (y : Fin r ↪ α) :
      |f z - f (mix z y (safe z y))| ≤ 2 * |f z| * hits z y := by
    by_cases he : ∀ i j, z i ≠ y j
    · have heq : mix z y (safe z y) = z := by
        funext i
        simp [mix, safe, he]
      rw [heq, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        by split <;> norm_num)
    · push Not at he
      obtain ⟨i, j, hij⟩ := he
      have h1 : 1 ≤ hits z y := by
        unfold hits
        rw [← sum_product' ]
        have ht := single_le_sum (f := fun p : Fin r × Fin r => if y p.2 =
          z p.1 then (1 : ℝ) else 0)
          (s := (univ : Finset (Fin r)) ×ˢ univ) (fun _ _ => by split <;> norm_num)
          (show (i, j) ∈ _ from mem_product.mpr ⟨mem_univ _, mem_univ _⟩)
        simpa only [hij,↓reduceIte] using ht
      apply le_trans (abs_sub _ _)
      apply le_trans _ (le_mul_of_one_le_right (by positivity) h1)
      linarith only [h (mix z y (safe z y))]
  have hsum := sum_le_sum (s := univ) (fun y _ => hdiff y)
  rw [← mul_sum] at hsum
  have hsmall : |f z - D α r f z| ≤ |f z| / 2 := by
    change |f z - (∑ y : Fin r ↪ α, f (mix z y (safe z y))) / n| ≤ _
    conv_lhs => rw [← mul_div_cancel_left₀ (f z) hn.ne', ← sub_div, abs_div, abs_of_pos hn]
    rw [div_le_iff₀ hn]
    have he : n * f z = ∑ _y : Fin r ↪ α, f z := by rw [sum_const, card_univ, nsmul_eq_mul]
    rw [he,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply hsum.trans
    have hu : 4 * ∑ y, hits z y ≤ n := hit_small hs z
    linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (f z))]
  have htri := abs_add_le (f z - D α r f z) (D α r f z)
  rw [sub_add_cancel] at htri
  linarith only [htri, hsmall, hf z, h x]

theorem invert (hs : 4 * r ^ 2 ≤ Fintype.card α)
    (f : (Fin r → α) → ℝ) (hf : ∀ z, |f z| ≤ 1) :
    ∃ F : (Fin r → α) → ℝ, (∀ z, |F z| ≤ 2) ∧
      ∀ z, f z = (∑ y : Fin r ↪ α, F (mix z y (safe z y))) /
        (Fintype.card (Fin r ↪ α) : ℝ) := by
  have hinj : Function.Injective (D α r) := by
    intro u v he
    have hb := bound hs (u - v) (b := 0) (by simp [map_sub, he])
    funext z
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hb z : |u z - v z| ≤ 0))
  obtain ⟨F, hF⟩ := (LinearMap.surjective_of_injective hinj) f
  refine ⟨F,?_, fun z => congrFun hF.symm z⟩
  intro z
  have hb := bound hs F (b := 1) (by rw [hF]; exact hf) z
  rwa [mul_one] at hb

end
end MaskedInverse

end

end BabaiDiameter

namespace BabaiDiameter

-- Decompose.lean
section

/-!
# Decomposition into harmonic functions on subtuples

Work first on the set of labels outside the prefix. Average mixed
differences against auxiliary tuples, retaining only the differences
whose selected coordinates avoid the auxiliary tuple. A swap proves
the zero-sum identity. The remaining estimates are pointwise.
-/

namespace Decompose
open Finset LowDegree PrefixMixing MatrixTransfer HarmonicSwap

variable {r : ℕ}

/-- The order given by `Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])`. -/
noncomputable def order (S : Finset (Fin r)) : Fin S.card ≃ ↥S :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])

/-- The enumeration chosen here is fixed throughout the decomposition. -/
noncomputable def pick (S : Finset (Fin r)) : Fin S.card ↪ Fin r where
  toFun j := (order S j).val
  inj' _ _ h := (order S).injective (Subtype.ext h)

theorem pick_mem (S : Finset (Fin r)) (j : Fin S.card) : pick S j ∈ S :=
  (order S j).property

theorem pick_onto {S : Finset (Fin r)} {j : Fin r} (hj : j ∈ S) :
    ∃ k, pick S k = j := by
  obtain ⟨k, hk⟩ := (order S).surjective ⟨j, hj⟩
  exact ⟨k, congrArg Subtype.val hk⟩

section Difference
variable {α : Type*}

/-- The uniform condition `∀ j ∈ S, ∀ k ∈ S, z j = z k → j = k`. -/
def distinctOn (S : Finset (Fin r)) (z : Fin r → α) : Prop :=
  ∀ j ∈ S, ∀ k ∈ S, z j = z k → j = k

/-- The admissible given by `Function.Injective y ∧ distinctOn S z ∧ ∀ j ∈ S, ∀ k, z j ≠ y k`. -/
def admissible (S : Finset (Fin r)) (z y : Fin r → α) : Prop :=
  Function.Injective y ∧ distinctOn S z ∧ ∀ j ∈ S, ∀ k, z j ≠ y k

/-- The term data in the decompose construction. -/
noncomputable def term (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (z y : Fin r → α) : ℝ := by
  classical
  exact if admissible S z y then diff S (fun R => F (mix z y R)) else 0

lemma admissible_update {S : Finset (Fin r)} {j : Fin r} (hj : j ∈ S)
    (z y : Fin r → α) (a : α) :
    admissible S (Function.update z j a) y ↔ distinctOn (S.erase j) z ∧
      Allowed S j z (a, y) := by
  constructor
  · rintro ⟨hy, hd, ha⟩
    refine ⟨?_, hy,?_, ha⟩
    · intro k hk l hl he
      obtain ⟨hkj, hkS⟩ := mem_erase.mp hk
      obtain ⟨hlj, hlS⟩ := mem_erase.mp hl
      exact hd k hkS l hlS (by simpa [hkj, hlj] using he)
    · intro k hk hkj he
      exact hkj (hd k hk j hj (by simpa [hkj] using he.symm))
  · rintro ⟨hd, hy, ha, hxy⟩
    refine ⟨hy,?_, hxy⟩
    intro k hk l hl he
    by_cases hkj : k = j
    · subst k
      by_cases hlj : l = j
      · exact hlj.symm
      · exact (ha l hl hlj (by simpa [hlj] using he)).elim
    · by_cases hlj : l = j
      · subst l
        exact (ha k hk hkj (by simpa [hkj] using he.symm)).elim
      · exact hd k (mem_erase.mpr ⟨hkj, hk⟩) l (mem_erase.mpr ⟨hlj, hl⟩)
          (by simpa [hkj, hlj] using he)

lemma term_congr (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (z z' y : Fin r → α) (he : ∀ j ∈ S, z j = z' j) :
    term S F z y = term S F z' y := by
  classical
  have heq (u v : Fin r → α) (h : ∀ j ∈ S, u j = v j) :
      admissible S u y → admissible S v y := by
    rintro ⟨hy, hd, ha⟩
    refine ⟨hy,?_,?_⟩
    · intro j hj k hk h'
      exact hd j hj k hk ((h j hj).trans (h'.trans (h k hk).symm))
    · intro j hj k
      rw [← h j hj]
      exact ha j hj k
  have ha : admissible S z y ↔ admissible S z' y :=
    ⟨heq z z' he, heq z' z (fun j hj => (he j hj).symm)⟩
  have hmix (R : Finset (Fin r)) (hr : R ∈ S.powerset) : mix z y R = mix z' y R := by
    funext j
    by_cases hj : j ∈ R
    · simp [mix, hj, he j (mem_powerset.mp hr hj)]
    · simp [mix, hj]
  have hd : diff S (fun R => F (mix z y R)) = diff S (fun R => F (mix z' y R)) := by
    unfold diff
    exact sum_congr rfl fun R hr => by simp only [hmix R hr]
  unfold term
  simp only [ha, hd]

variable [Fintype α] [DecidableEq α]

/-- The part given by `(∑ y : Fin r ↪ α, term S F z y) / (Fintype.card (Fin r ↪ α) : ℝ)`. -/
noncomputable def part (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (z : Fin r → α) : ℝ :=
  (∑ y : Fin r ↪ α, term S F z y) / (Fintype.card (Fin r ↪ α) : ℝ)

omit [DecidableEq α] in
lemma part_congr (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (z z' : Fin r → α) (he : ∀ j ∈ S, z j = z' j) : part S F z = part S F z' := by
  unfold part
  exact congrArg (fun x : ℝ => x / (Fintype.card (Fin r ↪ α) : ℝ))
    (sum_congr rfl fun y _ => term_congr S F z z' y he)

omit [DecidableEq α] in
/-- Summing a selected coordinate together with the auxiliary tuple
allows the involution exchanging the two entries in that coordinate. -/
lemma part_zero {S : Finset (Fin r)} {j : Fin r} (hj : j ∈ S)
    (F : (Fin r → α) → ℝ) (z : Fin r → α) :
    (∑ a, part S F (Function.update z j a)) = 0 := by
  classical
  have he (a : α) : (∑ y : Fin r ↪ α, term S F (Function.update z j a) y) =
      ∑ y : Fin r → α, term S F (Function.update z j a) y := by
    symm
    apply inj_sum _ _ (fun _ => rfl)
    intro y hy
    have hn : ¬admissible S (Function.update z j a) y := fun h => hy h.1
    simp [term, hn]
  unfold part
  simp only [he, ← sum_div]
  suffices hz : (∑ p : α × (Fin r → α), term S F (Function.update z j p.1) p.2) = 0 by
    rw [Fintype.sum_prod_type] at hz
    rw [hz, zero_div]
  by_cases hd : distinctOn (S.erase j) z
  · refine Eq.trans ?_ (sum_swap_zero hj F z)
    unfold pairs
    rw [sum_filter]
    apply sum_congr rfl
    rintro ⟨a, y⟩ _
    simp only [term, admissible_update hj, hd, true_and]
  · apply sum_eq_zero
    rintro ⟨a, y⟩ _
    simp [term, admissible_update hj, hd]

omit [DecidableEq α] [Fintype α] in
lemma term_bound (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (hf : ∀ z, |F z| ≤ 2) (z y : Fin r → α) :
    |term S F z y| ≤ (2 : ℝ) ^ (S.card + 1) := by
  classical
  unfold term
  split
  · unfold diff
    calc
      _ ≤ ∑ R ∈ S.powerset, |(-1 : ℝ) ^ (S.card-R.card) * F (mix z y R)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _R ∈ S.powerset, (2 : ℝ) := by
        apply sum_le_sum
        intro R _
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hf _
      _ = (2 : ℝ) ^ (S.card + 1) := by
        rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  · rw [abs_zero]
    positivity

omit [DecidableEq α] in
lemma part_bound (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (hf : ∀ z, |F z| ≤ 2) (z : Fin r → α) :
    |part S F z| ≤ (2 : ℝ) ^ (S.card + 1) := by
  unfold part
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ Fintype.card (Fin r ↪ α) from Nat.cast_nonneg _)]
  by_cases h : Fintype.card (Fin r ↪ α) = 0
  · rw [h, Nat.cast_zero, div_zero]
    positivity
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr
  calc
    _ ≤ ∑ y : Fin r ↪ α, |term S F z y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Fin r ↪ α, (2 : ℝ) ^ (S.card + 1) :=
      sum_le_sum fun y _ => term_bound S F hf z y
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- The fill given by `Function.extend (pick S) u base`. -/
noncomputable def fill (S : Finset (Fin r)) (base : Fin r → α)
    (u : Fin S.card → α) : Fin r → α :=
  Function.extend (pick S) u base

omit [DecidableEq α] [Fintype α] in
lemma fill_pick (S : Finset (Fin r)) (base : Fin r → α)
    (u : Fin S.card → α) (k : Fin S.card) : fill S base u (pick S k) = u k :=
  (pick S).injective.extend_apply _ _ _

/-- The subpart given by `part S F (fill S base u)`. -/
noncomputable def subpart (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (base : Fin r → α) (u : Fin S.card → α) : ℝ :=
  part S F (fill S base u)

omit [DecidableEq α] in
lemma subpart_eval (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (base z : Fin r → α) :
    subpart S F base (fun j => z (pick S j)) = part S F z := by
  apply part_congr
  intro k hk
  obtain ⟨l, rfl⟩ := pick_onto hk
  exact fill_pick _ _ _ _

omit [DecidableEq α] in
lemma subpart_support (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (base : Fin r → α) (u : Fin S.card → α) (hu : ¬Function.Injective u) :
    subpart S F base u = 0 := by
  classical
  unfold subpart part
  suffices he : (∑ y : Fin r ↪ α, term S F (fill S base u) y) = 0 by rw [he, zero_div]
  apply sum_eq_zero
  intro y _
  have hn : ¬ admissible S (fill S base u) y := by
    intro ha
    apply hu
    intro j k hjk
    exact (pick S).injective (ha.2.1 _ (pick_mem S j) _ (pick_mem S k)
      (by rw [fill_pick, fill_pick, hjk]))
  simp [term, hn]

omit [DecidableEq α] in
lemma subpart_zero (S : Finset (Fin r)) (F : (Fin r → α) → ℝ)
    (base : Fin r → α) (u : Fin S.card → α) (j : Fin S.card) :
    (∑ a, subpart S F base (Function.update u j a)) = 0 := by
  classical
  refine Eq.trans ?_ (part_zero (pick_mem S j) F (fill S base u))
  apply sum_congr rfl
  intro a _
  apply part_congr
  intro k hk
  obtain ⟨l, rfl⟩ := pick_onto hk
  rw [fill_pick]
  by_cases hj : l = j
  · subst l
    simp
  · have he : pick S l ≠ pick S j := fun h => hj ((pick S).injective h)
    simp [he, hj, fill_pick]

/-- For an injective argument the mask is precisely the set of positions
whose labels do not occur in the auxiliary tuple. -/
lemma part_sum (F : (Fin r → α) → ℝ) (z : Fin r → α)
    (hz : Function.Injective z) :
    (∑ S : Finset (Fin r), part S F z) =
      (∑ y : Fin r ↪ α, F (mix z y (univ.filter (fun i => ∀ j, z i ≠ y j)))) /
        (Fintype.card (Fin r ↪ α) : ℝ) := by
  classical
  unfold part
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  let A := univ.filter (fun i => ∀ j, z i ≠ y j)
  refine Eq.trans ?_ (sum_masked A F z y)
  rw [powerset_univ]
  apply sum_congr rfl
  intro S _
  have ha : admissible S z y ↔ S ⊆ A := by
    constructor
    · exact fun h j hj => mem_filter.mpr ⟨mem_univ _, h.2.2 j hj⟩
    · intro hS
      exact ⟨y.injective, fun _ _ _ _ he => hz he, fun _ hj => (mem_filter.mp (hS hj)).2⟩
  simp only [term, ha]

end Difference

section Lifting
variable {V : Type*} [Fintype V] [DecidableEq V] {i s : ℕ}

/-- Extend a function on the complement by zero on tuples hitting the prefix. -/
noncomputable def extendZero (x : Tuple V i)
    (g : (Fin s → ↥(Complement.outside x)) → ℝ) (z : Fin s → V) : ℝ :=
  if hz : ∀ j, z j ∈ Complement.outside x then g (fun j => ⟨z j, hz j⟩) else 0

lemma extendZero_val (x : Tuple V i) (g : (Fin s → ↥(Complement.outside x)) → ℝ)
    (w : Fin s → ↥(Complement.outside x)) :
    extendZero x g (fun j => (w j).val) = g w := by
  unfold extendZero
  rw [dite_eq_left (fun j => (w j).property)]

lemma extendZero_bound (x : Tuple V i) (g : (Fin s → ↥(Complement.outside x)) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ w, |g w| ≤ M) (z : Fin s → V) :
    |extendZero x g z| ≤ M := by
  unfold extendZero
  split
  · exact hg _
  · rw [abs_zero]
    exact hM

lemma extendZero_harmonic (x : Tuple V i)
    (g : (Fin s → ↥(Complement.outside x)) → ℝ)
    (hsupp : ∀ u, ¬Function.Injective u → g u = 0)
    (hsum : ∀ u j, ∑ a, g (Function.update u j a) = 0) :
    harmonic prefixRow x (extendZero x g) := by
  constructor
  · intro z hz
    unfold extendZero
    split
    · rename_i h
      apply hsupp
      intro hinj
      apply hz
      refine ⟨?_, fun j => Complement.mem_outside.mp (h j)⟩
      intro j k he
      exact hinj (Subtype.ext he)
    · rfl
  · intro z j
    by_cases he : ∃ a : V, ∀ k, Function.update z j a k ∈ Complement.outside x
    · obtain ⟨a, ha⟩ := he
      let w : Fin s → ↥(Complement.outside x) := fun k => ⟨Function.update z j a k, ha k⟩
      calc
        _ = ∑ b ∈ Complement.outside x, extendZero x g (Function.update z j b) := by
          symm
          apply sum_subset (subset_univ _)
          intro b _ hb
          have hn : ¬∀ k, Function.update z j b k ∈ Complement.outside x :=
            fun h => hb (by simpa using h j)
          exact dite_eq_right hn
        _ = ∑ b, g (Function.update w j b) := by
          refine sum_bij' (fun b hb => ⟨b, hb⟩) (fun b _ => b.val)
            (fun _ _ => mem_univ _) (fun b _ => b.property) (fun _ _ => rfl)
            (fun _ _ => rfl) ?_
          intro b hb
          have heq : Function.update z j b =
              fun k => (Function.update w j (⟨b, hb⟩ : ↥(Complement.outside x)) k).val := by
            funext k
            by_cases hk : k = j <;> simp [hk, w]
          rw [heq, extendZero_val]
        _ = 0 := hsum w j
    · apply sum_eq_zero
      intro a _
      exact dite_eq_right (show ¬∀ k, Function.update z j a k ∈ Complement.outside x
        from fun h => he ⟨a, h⟩)

end Lifting

variable {V : Type*} [Fintype V] [DecidableEq V] {i : ℕ}

omit [DecidableEq V] in
/-- Each summand is harmonic on its selected positions and has norm
at most 2^(|S|+1). The identity is asserted on every valid suffix. -/
theorem exists_parts (x : Tuple V i) (hsize : 4 * r ^ 2 ≤ Fintype.card V - i)
    (f : (Fin r → V) → ℝ) (hf : ∀ z, |f z| ≤ 1) :
    ∃ g : ∀ S : Finset (Fin r), (Fin S.card → V) → ℝ,
      (∀ S z, |g S z| ≤ (2 : ℝ) ^ (S.card + 1)) ∧
      (∀ S, harmonic prefixRow x (g S)) ∧
      ∀ z, valid (prefixRow x) z → f z = ∑ S, g S (fun j => z (pick S j)) := by
  classical
  have hs : 4 * r ^ 2 ≤ Fintype.card ↥(Complement.outside x) := by
    rw [Complement.card]
    exact hsize
  let test := fun w : Fin r → ↥(Complement.outside x) => f (fun j => (w j).val)
  obtain ⟨F, hbound, hF⟩ := MaskedInverse.invert hs test (fun _ => hf _)
  have hr : Fintype.card (Fin r) ≤ Fintype.card ↥(Complement.outside x) := by
    rw [Fintype.card_fin]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) r
    omega
  obtain ⟨base⟩ := Function.Embedding.nonempty_of_card_le hr
  refine ⟨fun S => extendZero x (subpart S F base),?_,?_,?_⟩
  · intro S z
    exact extendZero_bound x (subpart S F base) (by positivity)
      (fun u => part_bound S F hbound (fill S base u)) z
  · intro S
    exact extendZero_harmonic x _ (subpart_support S F base) (subpart_zero S F base)
  · intro z hz
    let w : Fin r → ↥(Complement.outside x) :=
      fun j => ⟨z j, Complement.mem_outside.mpr (hz.2 j)⟩
    have hw : Function.Injective w := fun _ _ he => hz.1 (congrArg Subtype.val he)
    refine (hF w).trans ((part_sum F w hw).symm.trans ?_)
    apply sum_congr rfl
    intro S _
    have he := extendZero_val x (subpart S F base) (fun j => w (pick S j))
    rw [subpart_eval] at he
    exact he.symm

end Decompose

end

-- StepBridge.lean
section

/-!
## Realize q independent steps by one law on permutations

A probability on the ball assigns equal weight to each distinct element.
The suffix may have any dependence on the initial prefix.
-/
open Finset LowDegree Law Law.Prob PrefixMixing WordBall MatrixTransfer
namespace StepBridge
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W i s : ℕ} {σ p : Prob V}

/-- The numerical on ball used in the step bridge estimate. -/
def onBall (S : Finset (Equiv.Perm V)) (W : ℕ) : Prob V where
  w g := if g ∈ ball S W then ((ball S W).card : ℝ)⁻¹ else 0
  nonneg g := by split <;> positivity
  total := by
    have hc : 0 < (ball S W).card := card_pos.mpr ⟨1, one_mem S W⟩
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity)]

lemma onBall_E (f : Equiv.Perm V → ℝ) :
    (onBall S W).E f = (∑ g : ↥(ball S W), f g.val) / (ball S W).card := by
  simp only [E, onBall, ite_mul, zero_mul,← sum_filter, filter_mem_eq_inter, univ_inter,
    ← mul_sum, div_eq_mul_inv]
  rw [mul_comm,← sum_attach (ball S W) f, univ_eq_attach]

theorem onBall_support (S : Finset (Equiv.Perm V)) (W : ℕ) :
    (onBall S W).Supported S W := by
  intro g hg
  by_contra h
  simp [onBall, h] at hg

/--
The ident given by `if g = 1 then 1 else 0 nonneg _ := by split <;> norm_num total := by
simp`.
-/
def ident (V : Type*) [Fintype V] [DecidableEq V] : Prob V where
  w g := if g = 1 then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp

/-- The chunk data in the step bridge construction. -/
def chunk (S : Finset (Equiv.Perm V)) (W : ℕ) (σ : Prob V) : ℕ → Prob V
  | 0 => ident V
  | q + 1 => (σ.thenP (onBall S W)).thenP (chunk S W σ q)

theorem support (hσ : σ.Supported S W) (q : ℕ) :
    (chunk S W σ q).Supported S (2 * q * W) := by
  induction q with
  | zero =>
    intro g hg
    have he : g = 1 := by by_contra h; simp [chunk, ident, h] at hg
    rw [he]
    exact one_mem _ _
  | succ q ih =>
    rw [chunk, show 2 * (q + 1) * W = W + W + 2 * q * W by ring]
    exact (hσ.thenP (onBall_support S W)).thenP ih

/-- The activity given by `f (onTuple i g x) (postperm (Fin s) g z)`. -/
def act (f : Tuple V i → (Fin s → V) → ℝ)
    (x : Tuple V i) (z : Fin s → V) (g : Equiv.Perm V) :=
  f (onTuple i g x) (postperm (Fin s) g z)

omit [Fintype V] [DecidableEq V] in
theorem act_mul (f : Tuple V i → (Fin s → V) → ℝ)
    (x : Tuple V i) (z : Fin s → V) (g h : Equiv.Perm V) :
    act f x z (h * g) = act f (onTuple i g x) (postperm (Fin s) g z) h := rfl

theorem chunk_E (S : Finset (Equiv.Perm V)) (W : ℕ) (σ : Prob V)
    (q : ℕ) (f : Tuple V i → (Fin s → V) → ℝ) (x : Tuple V i) (z : Fin s → V) :
    (chunk S W σ q).E (act f x z) =
    ((experiment S W i s σ.w σ.nonneg σ.total).step ^[q] f) x z := by
  induction q generalizing x z with
  | zero =>
    simp only [chunk, ident, E, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,↓reduceIte,
      act, onTuple_one, Function.iterate_zero_apply]
    rfl
  | succ q ih =>
    rw [chunk, E_thenP, Function.iterate_succ_apply', WordBall.step]
    simp only [act_mul, ih]
    rw [E_thenP]
    simp only [onBall_E]
    rfl

/-- Push the law forward to the observed prefix and any selected coordinates. -/
def joint (p : Prob V) (x : Tuple V i) (z : Fin s → V) (y : Tuple V i) (t : Fin s → V) : ℝ :=
  ∑ g, if onTuple i g x = y then if postperm (Fin s) g z = t then p.w g else 0 else 0

lemma joint_nn (p : Prob V) (x : Tuple V i) (z : Fin s → V) (y : Tuple V i) (t : Fin s → V) :
    0 ≤ joint p x z y t := by
  refine sum_nonneg fun g _ => ?_
  split
  · split
    · exact p.nonneg g
    · exact le_rfl
  · exact le_rfl

lemma marginal (p : Prob V) (x : Tuple V i) (z : Fin s → V) (y : Tuple V i) :
    (∑ t, joint p x z y t) = ∑ g, if onTuple i g x = y then p.w g else 0 := by
  unfold joint
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  by_cases h : onTuple i g x = y <;> simp [h]

lemma joint_one (p : Prob V) (x : Tuple V i) (z : Fin s → V) :
    (∑ y, ∑ t, joint p x z y t) = 1 := by
  simp only [marginal]
  rw [sum_comm]
  simp [p.total]

lemma joint_E (p : Prob V) (x : Tuple V i) (z : Fin s → V)
    (f : Tuple V i → (Fin s → V) → ℝ) :
    (∑ y, ∑ t, joint p x z y t * f y t) = p.E (act f x z) := by
  unfold joint
  simp only [sum_mul]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Tuple V i))) (t := (univ : Finset (Equiv.Perm V)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  simp [ite_mul, act]

theorem abs_chunk (p : Prob V) (S : Finset (Equiv.Perm V)) (W : ℕ) (σ : Prob V)
    (q : ℕ) (f : Tuple V i → (Fin s → V) → ℝ) (x : Tuple V i) (z : Fin s → V) :
    |(p.thenP (chunk S W σ q)).E (act f x z)| ≤
      ∑ y, ∑ t, joint p x z y t *
        |((experiment S W i s σ.w σ.nonneg σ.total).step ^[q] f) y t| := by
  rw [E_thenP, joint_E p x z (fun y t =>
    |((experiment S W i s σ.w σ.nonneg σ.total).step ^[q] f) y t|)]
  simp only [act_mul, chunk_E]
  unfold E
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro g _
  rw [abs_mul, abs_of_nonneg (p.nonneg g)]
  exact le_rfl

end
end StepBridge

end

-- TupleSplit.lean
section

/-! ## Conditioning a test on a prefix, using one fixed suffix type -/

open Finset LowDegree Law Law.Prob PrefixMixing WordBall MatrixTransfer StepBridge
namespace TupleSplit
noncomputable section
variable {V : Type*} {i r k : ℕ}

/-- The left data in the tuple split construction. -/
def left (x : Tuple V (i + r)) : Tuple V i where
  toFun j := x (finSumFinEquiv (.inl j))
  inj' _ _ h := Sum.inl.inj (finSumFinEquiv.injective (x.injective h))

/-- The right given by `fun j => x (finSumFinEquiv (.inr j))`. -/
def right (x : Tuple V (i + r)) : Fin r → V :=
  fun j => x (finSumFinEquiv (.inr j))

theorem ok (x : Tuple V (i + r)) : valid (prefixRow (left x)) (right x) := by
  constructor
  · intro j l h
    exact Sum.inr.inj (finSumFinEquiv.injective (x.injective h))
  · intro j l h
    exact Sum.inr_ne_inl (finSumFinEquiv.injective (x.injective h))

/-- The join data in the tuple split construction. -/
def join (x : Tuple V i) (z : Fin r → V) (h : valid (prefixRow x) z) : Tuple V (i + r) :=
  let a : Fin i ⊕ Fin r ↪ V := ⟨Sum.elim x z, by
    rintro (b|b) (c|c) he
    · exact congrArg Sum.inl (x.injective he)
    · exact (h.2 c b (Eq.symm he)).elim
    · exact (h.2 b c he).elim
    · exact congrArg Sum.inr (h.1 he)⟩
  finSumFinEquiv.symm.toEmbedding.trans a

theorem left_join (x : Tuple V i) (z : Fin r → V) (h : valid (prefixRow x) z) :
    left (join x z h) = x := by
  apply Function.Embedding.ext
  intro j
  simp [left, join]

theorem right_join (x : Tuple V i) (z : Fin r → V) (h : valid (prefixRow x) z) :
    right (join x z h) = z := by
  funext j
  simp [right, join]

theorem join_parts (x : Tuple V (i + r)) :
    join (left x) (right x) (ok x) = x := by
  apply Function.Embedding.ext
  intro j
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective j
  cases a <;> simp [left, right, join]

theorem left_act (x : Tuple V (i + r)) (g : Equiv.Perm V) :
    left (onTuple (i + r) g x) = onTuple i g (left x) := rfl
theorem right_act (x : Tuple V (i + r)) (g : Equiv.Perm V) :
    right (onTuple (i + r) g x) = postperm (Fin r) g (right x) := rfl

/-- A small-coordinate test only sees an (i+r)-tuple. -/
theorem small [Fintype V] [DecidableEq V] {p : Prob V} {e : ℝ} (hp : p.Err k e) (hk : i + r ≤ k)
    (hn : k ≤ Fintype.card V) (x : Tuple V i) (z : Fin r → V) (hz : valid (prefixRow x) z)
    (f : Tuple V i → (Fin r → V) → ℝ) (hf : ∀ x z, |f x z| ≤ 1) :
    |p.E (act f x z) - (unif V).E (act f x z)| ≤ e := by
  have h := hp.mono hk hn (join x z hz)
    (fun y => f (left y) (right y)) (fun _ => hf _ _)
  simp only [left_act, right_act, left_join, right_join] at h
  exact h

/-- The row test data in the tuple split construction. -/
def rowTest (F : Tuple V (i + r) → ℝ) (x : Tuple V i) (z : Fin r → V) : ℝ := by
  classical
  exact if h : valid (prefixRow x) z then F (join x z h) else 0

theorem row_ok (F : Tuple V (i + r) → ℝ) (hf : ∀ y, |F y| ≤ 1) (x : Tuple V i)
    (z : Fin r → V) : |rowTest F x z| ≤ 1 := by
  unfold rowTest
  split
  · exact hf _
  · simp

theorem row_full (F : Tuple V (i + r) → ℝ) (y : Tuple V (i + r)) :
    rowTest F (left y) (right y) = F y := by
  unfold rowTest
  rw [dite_eq_left (ok y), join_parts]

end
end TupleSplit

end

-- BlockTransfer.lean
section

/-! Transfer the harmonic estimate to a single law that works for every
choice of positions. The error e is the full ℓ¹ distance, twice TV. -/
open Finset LowDegree Law Law.Prob PrefixMixing WordBall MatrixTransfer StepBridge
namespace Blocks
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W i s t k D J : ℕ} {σ p : Prob V} {e δ : ℝ}

/-- The uniform condition on contracts used in the blocks argument. -/
def Contracts (q : Prob V) (J t : ℕ) (δ : ℝ) : Prop :=
  ∀ {i s : ℕ}, i ≤ J → t ≤ s → s ≤ 2 * t →
  ∀ {p : Prob V} {e : ℝ}, p.Err i e →
    ∀ (x : Tuple V i) (z : Fin s → V) (f : Tuple V i → (Fin s → V) → ℝ),
    Walk.GoodTest (harmonic prefixRow) f → (∀ y w, |f y w| ≤ 1) →
    |(p.thenP q).E (act f x z)| ≤ e / 2 + δ

lemma contracts (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hn : 9 ≤ Fintype.card V)
    (hD : (100 / alpha) * Real.log (Fintype.card V) ≤ D)
    (hJ : D < J) (hJ₁ : (J : ℝ) ≤ (1 + alpha / 1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - eta) * exponent S W)
    (hJ₃ : (J : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 1000))
    (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w) :
    Contracts (chunk S W σ ⌈100000 * Real.log (Fintype.card V)⌉₊) J
      ⌊alpha * D / Real.log (Fintype.card V)⌋₊ (Real.exp (-50 * (alpha * D))) := by
  intro i s hi hs hs' p e hp x z f hf hf1
  have ht : tv (joint p x z) ≤ e / 2 := by
    unfold tv
    simp only [marginal]
    exact div_le_div_of_nonneg_right ((err_iff p i e).mp hp x) (by norm_num)
  refine (abs_chunk p S W σ _ f x z).trans ?_
  exact (equation_fourteen hsymm h hn hD hJ hJ₁ hJ₂ hJ₃ hi hs hs'
    σ.w σ.nonneg σ.total hinv hmix hf hf1 (joint p x z) (joint_nn p x z)
    (joint_one p x z)).trans (add_le_add ht le_rfl)

/-- Compare with the same steps started at uniform. This avoids changing
coordinates or proving that the mean vanishes a second time. -/
lemma compare {q : Prob V} (hq : Contracts q J t δ) (hi : i ≤ J)
    (hs : t ≤ s) (hs' : s ≤ 2 * t) (hp : p.Err i e) (he : 0 ≤ e)
    (x : Tuple V i) (z : Fin s → V) (f : Tuple V i → (Fin s → V) → ℝ)
    (hf : Walk.GoodTest (harmonic prefixRow) f) (hf1 : ∀ y w, |f y w| ≤ 1) :
    |(p.thenP q).E (act f x z) - (unif V).E (act f x z)| ≤ 2 * (e + δ) := by
  have hu : (unif V).Err i 0 := by intro x f _; simp
  have ha := hq hi hs hs' hp x z f hf hf1
  have hb := hq hi hs hs' hu x z f hf hf1
  rw [unif_thenP] at hb
  exact (abs_sub _ _).trans (by linarith only [ha, hb, he])

end
end Blocks

end

-- BlockExtension.lean
section

/-!
# Extending the mixing bound to all bounded tests

For each final prefix, decompose its row of the test. The law does not
depend on the test or the tuple. The prefix and suffix use the same
permutation, even when a term only uses part of the suffix.
-/

open Finset LowDegree Law Law.Prob PrefixMixing WordBall MatrixTransfer StepBridge
namespace Blocks
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i s t k J : ℕ}
  {q p : Prob V} {e δ : ℝ}

lemma unit_term (hq : Contracts q J t δ) (hp : p.Err k e)
    (hi : i + t ≤ k) (hk : k ≤ J) (hn : J ≤ Fintype.card V)
    (he : 0 ≤ e) (hd : 0 ≤ δ) (hs : s ≤ 2 * t)
    (x : Tuple V i) (z : Fin s → V) (hz : valid (prefixRow x) z)
    (f : Tuple V i → (Fin s → V) → ℝ) (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ y w, |f y w| ≤ 1) :
    |(p.thenP q).E (act f x z) - (unif V).E (act f x z)| ≤ 2 * (e + δ) := by
  by_cases h : s ≤ t
  · exact (TupleSplit.small (hp.thenP q) (by omega : i + s ≤ k) (hk.trans hn)
      x z hz f hf1).trans (by linarith)
  · exact compare hq (by omega : i ≤ J) (by omega : t ≤ s) hs
      (hp.mono (by omega : i ≤ k) (hk.trans hn)) he x z f hf hf1

lemma term (hq : Contracts q J t δ) (hp : p.Err k e)
    (hi : i + t ≤ k) (hk : k ≤ J) (hn : J ≤ Fintype.card V)
    (he : 0 ≤ e) (hd : 0 ≤ δ) (hs : s ≤ 2 * t)
    (x : Tuple V i) (z : Fin s → V) (hz : valid (prefixRow x) z)
    (g : Tuple V i → (Fin s → V) → ℝ) (hg : Walk.GoodTest (harmonic prefixRow) g)
    {C : ℝ} (hC : 0 < C) (hb : ∀ y w, |g y w| ≤ C) :
    |(p.thenP q).E (act g x z) - (unif V).E (act g x z)| ≤ C * (2 * (e + δ)) := by
  let f := fun y w => g y w / C
  have hf : Walk.GoodTest (harmonic prefixRow) f := by
    intro y
    constructor
    · intro w hw
      simp [f, (hg y).1 w hw]
    · intro w j
      simp only [f,← sum_div, (hg y).2 w j, zero_div]
  have hf1 : ∀ y w, |f y w| ≤ 1 := by
    intro y w
    simp only [f, abs_div, abs_of_pos hC, div_le_iff₀ hC, one_mul]
    exact hb y w
  have hscale : act g x z = fun u => C * act f x z u := by
    funext u
    simp only [act, f, mul_div_cancel₀ _ hC.ne']
  rw [hscale, E_mul, E_mul,← mul_sub, abs_mul, abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left (unit_term hq hp hi hk hn he hd hs x z hz f hf hf1) hC.le

lemma sum_two_pow (r : ℕ) :
    (∑ T : Finset (Fin r), (2 : ℝ) ^ T.card) = 3 ^ r := by
  have h := Finset.prod_one_add (f := fun _ : Fin r => (2 : ℝ)) univ
  rw [powerset_univ] at h
  simpa only [prod_const, card_univ, Fintype.card_fin, show (1 : ℝ) + 2 = 3 by norm_num] using
    h.symm

/-- A common error bound for every bounded test on the enlarged tuple. -/
theorem extend (hq : Contracts q J t δ) (hp : p.Err k e)
    (hi : i + t ≤ k) (hk : k ≤ J) (hn : J ≤ Fintype.card V)
    (he : 0 ≤ e) (hd : 0 ≤ δ) (hsize : 4 * (2 * t) ^ 2 ≤ Fintype.card V - i) :
    (p.thenP q).Err (i + 2 * t) (4 * (3 : ℝ) ^ (2 * t) * (e + δ)) := by
  intro y F hF
  choose g hb hg heq using (fun x : Tuple V i =>
    Decompose.exists_parts x hsize (TupleSplit.rowTest F x) (TupleSplit.row_ok F hF x))
  let U (T : Finset (Fin (2 * t))) := fun x => g x T
  let z (T : Finset (Fin (2 * t))) := fun j => TupleSplit.right y (Decompose.pick T j)
  have hz (T : Finset (Fin (2 * t))) : valid (prefixRow (TupleSplit.left y)) (z T) :=
    ⟨(TupleSplit.ok y).1.comp (Decompose.pick T).injective,
      fun j => (TupleSplit.ok y).2 (Decompose.pick T j)⟩
  let H (T : Finset (Fin (2 * t))) := act (U T) (TupleSplit.left y) (z T)
  have hrec (a : Equiv.Perm V) : F (onTuple (i + 2 * t) a y) = ∑ T, H T a := by
    let w := onTuple (i + 2 * t) a y
    exact (TupleSplit.row_full F w).symm.trans
      (heq (TupleSplit.left w) (TupleSplit.right w) (TupleSplit.ok w))
  have hExp (v : Prob V) :
      v.E (fun a => F (onTuple (i + 2 * t) a y)) = ∑ T, v.E (H T) := by
    simp only [E, hrec, mul_sum]
    rw [sum_comm]
  rw [hExp, hExp,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ T : Finset (Fin (2 * t)), (2 : ℝ) ^ (T.card + 1) * (2 * (e + δ)) := by
      refine sum_le_sum fun T _ => ?_
      have hs : T.card ≤ 2 * t := by simpa using Finset.card_le_univ T
      exact term hq hp hi hk hn he hd hs (TupleSplit.left y) (z T) (hz T) (U T)
        (fun x => hg x T) (by positivity) (fun x => hb x T)
    _ = _ := by
      simp only [pow_succ,← sum_mul, sum_two_pow]
      ring

/-- This also covers the last block, which may add fewer than t points. -/
theorem add_block (hq : Contracts q J t δ) (hp : p.Err k e)
    (ht : 2 * t ≤ k) (hk : k ≤ J) (hn : 16 * t ^ 2 + J ≤ Fintype.card V)
    (he : 0 ≤ e) (hd : 0 ≤ δ) :
    (p.thenP q).Err (min (k + t) J) (4 * (3 : ℝ) ^ (2 * t) * (e + δ)) := by
  let i := min (k + t) J - 2 * t
  have hi : i + 2 * t = min (k + t) J := by unfold i; omega
  have hsize : 4 * (2 * t) ^ 2 ≤ Fintype.card V-i := by
    rw [show 4 * (2 * t) ^ 2 = 16 * t ^ 2 by ring]
    omega
  rw [← hi]
  exact extend hq hp (by omega) hk (by omega) he hd hsize

end
end Blocks

end

-- PropositionNine.lean
section

/-!
# Proposition 9

An accurate law on the word ball at D gives a symmetric accurate law
at J. Every error bound holds for every starting tuple. The estimate
for events is given explicitly by the last theorem.
-/
open Finset LowDegree Law Law.Prob

namespace Law.Prob
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {p : Prob V} {e : ℝ}

theorem accurate_iff (p : Prob V) (k : ℕ) :
    Accuracy.Accurate k p.w ↔ p.Err k (2 * Real.exp (-10 * k)) := by
  rw [err_iff]
  constructor
  · intro h x
    linarith only [h x]
  · intro h x
    linarith only [h x]

/-- Use the signed indicator to recover the factor 1/2 in total variation. -/
theorem Err.event (hp : p.Err k e) (x : Tuple V k) (A : Finset (Tuple V k)) :
    |(∑ g, if onTuple k g x ∈ A then p.w g else 0) -
      (A.card : ℝ) / Fintype.card (Tuple V k)| ≤ e / 2 := by
  let f := fun y : Tuple V k => if y ∈ A then (1 : ℝ) else 0
  have h := hp x (fun y => 2 * f y - 1) (by intro y; unfold f; split <;> norm_num)
  have hA : (unif V).E (fun g => f (onTuple k g x)) =
      (A.card : ℝ) / Fintype.card (Tuple V k) := by
    rw [E_unif]
    simp only [f, mul_ite, mul_one, mul_zero,← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hB : p.E (fun g => f (onTuple k g x)) =
      ∑ g, if onTuple k g x ∈ A then p.w g else 0 := by
    simp only [E, f, mul_ite, mul_one, mul_zero]
  rw [E_sub, E_sub, E_const, E_const, sub_sub_sub_cancel_right, E_mul, E_mul, hA, hB,
    ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith only [h]

end Law.Prob

namespace Blocks
variable {V : Type*} [Fintype V] [DecidableEq V]
    {p q : Prob V} {J k t : ℕ} {ε δ : ℝ}

/-- Uniform upper bound on the total variation distance of the tuple rows. -/
def WithinTV (p : Prob V) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x : Tuple V k, (∑ y : Tuple V k, |p.imageMass x y -
    (Fintype.card (Tuple V k) : ℝ)⁻¹|) / 2 ≤ ε

end Blocks

namespace WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W D J : ℕ} {σ : Prob V}

/-- Proposition 9 with an explicit radius. The assumptions imply D ≤ n^(1/1000).
The construction works for any natural radius W. -/
theorem proposition_nine (hsymm : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hn : 9 ≤ Fintype.card V)
    (hD : (100 / alpha) * Real.log (Fintype.card V) ≤ D)
    (hJ : D < J) (hJ₁ : (J : ℝ) ≤ (1 + alpha / 1000) * D)
    (hJ₂ : (J : ℝ) ≤ (1 - eta) * exponent S W)
    (hJ₃ : (J : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 1000))
    (hσ : σ.Supported S W) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    ∃ (R : ℕ) (ρ : Prob V), (R : ℝ) ≤ 10 ^ 30 * W * (Real.log (Fintype.card V)) ^ 2 ∧
      ρ.Supported S R ∧ (∀ g, ρ.w g⁻¹ = ρ.w g) ∧ Accuracy.Accurate J ρ.w := by
  let t := ⌊alpha * D / Real.log (Fintype.card V)⌋₊
  let q := ⌈100000 * Real.log (Fintype.card V)⌉₊
  let A := alpha * D
  let ν := StepBridge.chunk S W σ q
  have hc : Blocks.Contracts ν J t (Real.exp (-50 * A)) :=
    Blocks.contracts hsymm h hn hD hJ hJ₁ hJ₂ hJ₃ hinv hmix
  obtain ⟨b, l, hb, ht, hroom, hl, hR, hErr⟩ :=
    Iteration.bounds (Fintype.card V) D J hn hD hJ hJ₁ hJ₃
  have step (k : ℕ) (e : ℝ) (v : Prob V) (R : ℕ)
      (hk : D ≤ k) (hk' : k < J) (he : 0 ≤ e) (hv : v.Err k e) (hs : v.Supported S R) :
      ∃ u : Prob V, u.Err (min (k + t) J) (4 * (3 : ℝ) ^ (2 * t) * (e + Real.exp (-50 * A))) ∧
        u.Supported S (R + 2 * q * W) :=
    ⟨v.thenP ν, Blocks.add_block hc hv (ht.trans hk) hk'.le hroom he (Real.exp_pos _).le,
      hs.thenP (StepBridge.support hσ q)⟩
  obtain ⟨u, hu, hub⟩ := Iteration.grow (t:=t) (q:=q) A hJ σ
    ((accurate_iff σ D).mp hmix) hσ step b hb
  obtain ⟨ρ, hρ, hρS, hsym⟩ :=
    Law.Prob.amplify hsymm hu (Iteration.err_nonneg t A D b) hub l hl
  refine ⟨2 * l * ((1 + 2 * b * q) * W), ρ,?_, hρS, hsym,?_⟩
  · calc
      _ = (2 * l * (1 + 2 * b * q) : ℝ) * W := by push_cast; ring
      _ ≤ (10 ^ 30 * (Real.log (Fintype.card V)) ^ 2) * W :=
        mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg W)
      _ = _ := by ring
  · apply (accurate_iff ρ J).mpr
    intro x f hf
    exact ((hρ x f hf).trans hErr).trans (by linarith only [Real.exp_pos (-10 * (J : ℝ))])

end WordBall

end

-- Envelope.lean
section

/-!
# One point with an error function on prefixes

The same exceptional prefixes work for every bounded harmonic test.
Keeping this fact before taking expectations allows one product of
permutations to control the average error at every prefix length.
-/
open Finset LowDegree LayerNorm SupersetMap PrefixMixing MatrixTransfer
open Law Law.Prob WordBall BoundaryDecay StepBridge

namespace Ten
noncomputable section

/-- The av given by `(Fintype.card A : ℝ)⁻¹ * ∑ x, f x`. -/
def av {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ x, f x

variable {V : Type*} [Fintype V] [DecidableEq V] {i s m D : ℕ}
    {G C : Type*} [Fintype G] [Fintype C]

/-- Equation (13) before averaging the error over the starting law. -/
theorem field_pointwise (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2 * s ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (M : Rows (Entry V m s))
    (W : Walk G (Tuple V i) (Fin s → V)) (J : Cells W C) (w : G → Equiv.Perm V)
    (hpref : ∀ g x j, W.p g x j = w g (x j))
    (hsuf : ∀ g z, W.s g z = postperm (Fin s) (w g) z)
    (hmat : ∀ x (z t : Tuple V s), J.matrix (fun g => postperm (Fin s) (w g)) x z t =
        relabel i σ M (index x, z, t))
    (c p δ lam r R : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hrate : lam + δ ≤ r ^ 2)
    (hnum : (max ξ (beta m i (D-2 * s))) ^ 2 * meanSq M ≤ p * δ ^ 2)
    (hZ : ∀ x : Tuple V i, ∀ v : (Fin s → V) → ℝ, harmonic prefixRow x v →
      form (block (relabel i (uniformWeight _) M) (index x)) v ≤ lam * PrefixMixing.sq v)
    (q : ℕ) :
    ∃ a : Tuple V i → ℝ, (∀ x, 0 ≤ a x) ∧ c * ∑ x, a x ≤ (q : ℝ) * p + r ^ q * R ∧
      ∀ f : Tuple V i → (Fin s → V) → ℝ, Walk.GoodTest (harmonic prefixRow) f →
        (∀ x z, |f x z| ≤ 1) → (∀ x, PrefixMixing.sq (f x) ≤ R ^ 2) →
        ∀ x z, |(W.step ^[q] f) x z| ≤ a x := by
  let R₁ := J.matrix (fun g => postperm (Fin s) (w g))
  let E := relabel i (centeredWeight σ) M
  let Z := fun x : Tuple V i => R₁ x - block E (index x)
  have hE : c * ∑ x, frobSq (R₁ x - Z x) ≤ p * δ ^ 2 := by
    change c * ∑ x, frobSq (R₁ x - (R₁ x - block E (index x))) ≤ _
    simp only [sub_sub_cancel]
    rw [mean_block E c hc1]
    exact (lemma_six hi hm hs hn σ hσ hone hinv hξ hmix M).trans hnum
  have hz : ∀ x v, harmonic prefixRow x v → form (Z x) v ≤ lam * PrefixMixing.sq v := by
    intro x v hv
    apply le_trans _ (hZ x v hv)
    apply le_of_eq
    apply form_congr x v hv
    intro z t
    simp only [Z, R₁, Pi.sub_apply, hmat, block, z.injective, t.injective,↓reduceDIte,
      E, centered_entry]
    exact sub_sub_cancel (relabel i σ M (index x, z, t)) (relabel i (uniformWeight _) M (index x,
      z, t))
  let u := fun g => postperm (Fin s) (w g)
  let E := fun x => frobSq (J.matrix u x - Z x)
  let bad := fun x => δ ^ 2 < E x
  let _ : DecidablePred bad := fun x => inferInstanceAs (Decidable (δ ^ 2 < E x))
  have h0 (x : Tuple V i) : 0 ≤ E x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsmall (x : Tuple V i) (hx : ¬ bad x) (v : (Fin s → V) → ℝ) (hv : harmonic prefixRow x v) :
      ∑ t, J.wt x t * PrefixMixing.sq (J.action u x v t) ≤ r ^ 2 * PrefixMixing.sq v := by
    change J.energy u x v ≤ _
    rw [J.energy_eq_form]
    have hb := form_bound (J.matrix u x - Z x) v δ hδ.le (le_of_not_gt hx)
    rw [form_sub] at hb
    have h := mul_le_mul_of_nonneg_right hrate
      (show 0 ≤ PrefixMixing.sq v from sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hb, h, hz x v hv]
  have hstep := harmonic_step W prefixRow w hpref hsuf
  have hcontract (F : Tuple V i → (Fin s → V) → ℝ) (A : ℝ)
      (hF : Walk.GoodTest (harmonic prefixRow) F)
      (hA : ∀ y, PrefixMixing.sq (F y) ≤ A ^ 2) (x : Tuple V i) (hx : ¬ bad x) :
      PrefixMixing.sq (W.step F x) ≤ (r * A) ^ 2 := by
    apply row_bound (J.wt x) (J.action u x (W.step F x)) (fun t => F (J.Y x t))
      _ r A (J.wt_nonneg x) (J.wt_one x)
    · simpa only [PrefixMixing.sq, pow_two] using J.pairing u hsuf x F (W.step F x)
    · exact hsmall x hx _ (hstep F hF x)
    · exact fun _ => hA _
  refine ⟨fun x => W.err bad q x + r ^ q * R,
    fun x => add_nonneg (W.err_nonneg bad q x) (by positivity), ?_, ?_⟩
  · have hcR : c * (∑ _x : Tuple V i, r ^ q * R) = r ^ q * R := by
      rw [mul_sum,← sum_mul, hc1, one_mul]
    rw [sum_add_distrib, mul_add, W.sum_err,← mul_assoc, mul_comm c (q : ℝ), mul_assoc, hcR]
    exact add_le_add (mul_le_mul_of_nonneg_left (exceptional hc hδ E h0 hE)
      (Nat.cast_nonneg q)) le_rfl
  · intro f hf hf1 hf2
    exact W.test_bound bad _ r R hr hR (harmonic_zero prefixRow) hstep hcontract q hf hf1 hf2

variable {S : Finset (Equiv.Perm V)} {W F : ℕ}

/-- The uniform condition on envelope used in the ten argument. -/
def Envelope (w : Prob V) (i : ℕ) (a : Tuple V i → ℝ) : Prop :=
  ∀ f : Tuple V i → (Fin 1 → V) → ℝ, Walk.GoodTest (harmonic prefixRow) f →
    (∀ x z, |f x z| ≤ 1) → ∀ x z, |w.E (act f x z)| ≤ a x

theorem one_point_envelope (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2 * W), g ≠ 1 → (fixed g).card ≤ F)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V - i)
    (hd : 2 ≤ D) (hD : D ≤ Fintype.card V)
    (σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w)
    (p δ r : ℝ) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hrate : singleRate S W m i F + δ ≤ r ^ 2)
    (hnum : (max (2 * Real.exp (-10 * D)) (LayerNorm.beta m i (D - 2))) ^ 2 *
        ((F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W)) ≤ p * δ ^ 2)
    (q : ℕ) :
    ∃ a : Tuple V i → ℝ, (∀ x, 0 ≤ a x) ∧ av a ≤ (q : ℝ) * p + r ^ q * Real.sqrt (Fintype.card V :
      ℝ) ∧
      Envelope (chunk S W σ q) i a := by
  let u := BallMixing.weights (images S W m) (uniformWeight _)
  have hu (P : Layer V m) (l : Tuple V m) (b : ↥(ball S W)) : 0 ≤ u P l b := by
    unfold u BallMixing.weights uniformWeight
    split <;> positivity
  have h1 (P : Layer V m) (b : ↥(ball S W)) :
      ∑ l, u P l b = uniformWeight _ b := by simp [u, BallMixing.weights]
  have hag (P : Layer V m) (l : Tuple V m) (b c : ↥(ball S W))
      (hb : u P l b ≠ 0) (hc : u P l c ≠ 0) :
      ∀ v ∈ P.val, element S W b v = element S W c v := by
    have he (d : ↥(ball S W)) (hd' : u P l d ≠ 0) : images S W m P d = l := by
      by_contra hh
      simp [u, BallMixing.weights, hh] at hd'
    exact agree S W m P b c ((he b hb).trans (he c hc).symm)
  let J := ClassWalk.cells i m 1 hi hm (element S W) σ.w (uniformWeight _) σ.nonneg σ.total
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) uniformWeight_sum u hu h1 hag
  have hp : 0 < Fintype.card (Tuple V i) := by
    rw [label_card, Nat.descFactorial_pos]
    exact hi.trans hm
  have hc1 : (∑ _x : Tuple V i, (Fintype.card (Tuple V i) : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have he := (mul_le_mul_of_nonneg_left (single_bound hs (by omega) hm hF)
      (sq_nonneg _)).trans hnum
  obtain ⟨a, ha, hav, hpoint⟩ := field_pointwise hi hm (by omega : 2 * 1 ≤
    D) hD σ.w σ.nonneg σ.total hinv
    (by positivity : 0 ≤ 2 * Real.exp (-10 * D)) (Accuracy.spectral σ.w hinv hmix)
    (M S W m 1) _ J (ClassWalk.move (element S W)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (ClassMatrix.matrix_eq (element S W) σ.w u J rfl) _ p δ _ r _
    (by positivity) hc1 hδ hr (Real.sqrt_nonneg _) hrate he (single_form hs hF hi hm hn)
    q
  refine ⟨a, ha, hav,?_⟩
  intro f hf hf1 x z
  rw [chunk_E]
  refine hpoint f hf hf1 ?_ x z
  intro y
  rw [Real.sq_sqrt (by positivity)]
  simpa only [pow_one] using ConditionalMixing.bounded_sq (hf1 y)

end
end Ten

end

-- RowTV.lean
section

/-!
# Total variation of a single row

The distance of a row from the uniform law is the largest excess
expectation of a test with values in the unit interval.
-/

open Law Law.Prob LowDegree Finset
namespace Ten
noncomputable section

/-- The uniform condition `∀ x, 0 ≤ f x ∧ f x ≤ 1`. -/
def unitTest {A : Type*} (f : A → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

variable {V : Type*} [Fintype V] [DecidableEq V] {i : ℕ}

/-- The eval row given by `w.E (fun g => f (onTuple i g x))`. -/
def evalRow (w : Prob V) (x : Tuple V i) (f : Tuple V i → ℝ) : ℝ :=
  w.E (fun g => f (onTuple i g x))

/-- The distance given by `(∑ y, |w.imageMass x y - (Fintype.card (Tuple V i) : ℝ)⁻¹|) / 2`. -/
def dist (w : Prob V) (x : Tuple V i) : ℝ :=
  (∑ y, |w.imageMass x y - (Fintype.card (Tuple V i) : ℝ)⁻¹|) / 2

theorem eval_unif (x : Tuple V i) (f : Tuple V i → ℝ) :
    evalRow (unif V) x f = av f := by
  rw [evalRow, E_unif, ← mul_sum, av]

theorem row_excess (w : Prob V) (x : Tuple V i) (f : Tuple V i → ℝ) :
    evalRow w x f - av f =
      ∑ y, (w.imageMass x y - (Fintype.card (Tuple V i) : ℝ)⁻¹) * f y := by
  rw [← eval_unif x f]
  exact E_diff w x f

theorem error_sum (w : Prob V) (x : Tuple V i) :
    (∑ y, (w.imageMass x y - (Fintype.card (Tuple V i) : ℝ)⁻¹)) = 0 := by
  have h := E_diff w x (fun _ => 1)
  simp only [E_const, sub_self, mul_one] at h
  exact h.symm

theorem eval_le (w : Prob V) (x : Tuple V i) {f : Tuple V i → ℝ}
    (hf : unitTest f) : evalRow w x f ≤ av f + dist w x := by
  let r (y : Tuple V i) := w.imageMass x y - (Fintype.card (Tuple V i) : ℝ)⁻¹
  have hpoint (y) : r y * f y * 2 ≤ |r y| + r y := by
    rcases le_total 0 (r y) with h | h
    · rw [abs_of_nonneg h]
      linarith only [mul_le_of_le_one_right h (hf y).2]
    · rw [abs_of_nonpos h]
      linarith only [mul_nonpos_of_nonpos_of_nonneg h (hf y).1]
  have hsum := sum_le_sum (s := univ) (fun y _ => hpoint y)
  have hzero : ∑ y, r y = 0 := error_sum w x
  rw [← sum_mul, sum_add_distrib, hzero, add_zero] at hsum
  have he : evalRow w x f - av f = ∑ y, r y * f y := row_excess w x f
  change evalRow w x f ≤ av f + (∑ y, |r y|) / 2
  linarith only [hsum, he]

/-- The indicator of the positive part attains the distance. -/
theorem dist_le (w : Prob V) (x : Tuple V i) {e : ℝ}
    (h : ∀ f, unitTest f → evalRow w x f ≤ av f + e) : dist w x ≤ e := by
  let r (y : Tuple V i) := w.imageMass x y - (Fintype.card (Tuple V i) : ℝ)⁻¹
  let f (y : Tuple V i) : ℝ := if 0 ≤ r y then 1 else 0
  have hf : unitTest f := by intro y; unfold f; split <;> simp
  have hpoint (y) : r y * f y * 2 = |r y| + r y := by
    unfold f
    split
    · rename_i hy
      rw [abs_of_nonneg hy, mul_one, mul_two]
    · rename_i hy
      rw [abs_of_neg (lt_of_not_ge hy), mul_zero, zero_mul, neg_add_cancel]
  have hsum := sum_congr (s₁ := univ) rfl (fun y _ => hpoint y)
  have hzero : ∑ y, r y = 0 := error_sum w x
  rw [← sum_mul, sum_add_distrib, hzero, add_zero] at hsum
  have he : evalRow w x f - av f = ∑ y, r y * f y := row_excess w x f
  change (∑ y, |r y|) / 2 ≤ e
  linarith only [hsum, he, h f hf]

theorem dist_zero (w : Prob V) (x : Tuple V 0) : dist w x = 0 := by
  apply le_antisymm
  · apply dist_le
    intro f _
    have ht (g : Equiv.Perm V) : onTuple 0 g x = x :=
      Function.Embedding.ext fun j => Fin.elim0 j
    rw [← eval_unif x f]
    simp only [evalRow, ht, E_const, add_zero, le_rfl]
  · exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem av_eval (w : Prob V) (f : Tuple V i → ℝ) :
    av (fun y => evalRow w y f) = av f := by
  unfold av evalRow E
  rw [sum_comm]
  simp only [← mul_sum, Equiv.sum_comp, ← sum_mul, w.total, one_mul]

theorem unit_eval (w : Prob V) {f : Tuple V i → ℝ} (hf : unitTest f) :
    unitTest (fun y => evalRow w y f) := by
  intro y
  constructor
  · exact sum_nonneg fun g _ => mul_nonneg (w.nonneg g) (hf _).1
  · refine (le_abs_self _).trans (w.abs_E_le _ ?_)
    intro g
    rw [abs_of_nonneg (hf _).1]
    exact (hf _).2

theorem eval_then (w v : Prob V) (x : Tuple V i) (f : Tuple V i → ℝ) :
    evalRow (w.thenP v) x f = evalRow w x (fun y => evalRow v y f) := by
  simp only [evalRow, E_thenP, onTuple_mul]

end
end Ten

end

-- AppendOne.lean
section

/-!
# Extending a prefix by one point

Average over the points available outside the prefix. Subtracting this
average gives a harmonic test on one position.
-/
open Finset LowDegree Law Law.Prob PrefixMixing MatrixTransfer StepBridge TupleSplit
  _root_.BabaiDiameter.Complement

namespace Ten
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i : ℕ}

/-- Uniform average of a test over the last coordinate outside the prefix. -/
def bar (f : Tuple V (i + 1) → ℝ) (x : Tuple V i) : ℝ :=
  (∑ y ∈ outside x, rowTest f x (fun _ => y)) / ((Fintype.card V-i : ℕ) : ℝ)

lemma valid_one {x : Tuple V i} {z : Fin 1 → V} (hz : z 0 ∈ outside x) :
    valid (prefixRow x) z := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  intro j
  rw [show j = 0 from Subsingleton.elim _ _]
  exact mem_outside.mp hz

lemma last_outside (y : Tuple V (i + 1)) :
    right y 0 ∈ outside (left y) :=
  mem_outside.mpr ((ok y).2 0)

lemma outside_size (x : Tuple V i) : (outside x).card = Fintype.card V - i := by
  rw [← Fintype.card_coe, Complement.card]

lemma row_const {x : Tuple V i} {v : V} (hv : v ∈ outside x)
    (f : Tuple V (i + 1) → ℝ) :
    rowTest f x (fun _ => v) =
      f (TupleSplit.join x (fun _ : Fin 1 => v) (valid_one (z := fun _ => v) hv)) := by
  unfold rowTest
  rw [dite_eq_left (valid_one (z := fun _ => v) hv)]

/-- Each full tuple arises once from a prefix and a permitted last entry. -/
lemma sum_extension (f : Tuple V (i + 1) → ℝ) :
    ∑ x : Tuple V i, ∑ v ∈ outside x, rowTest f x (fun _ => v) = ∑ y, f y := by
  rw [sum_sigma' (σ := fun _ => V)]
  refine sum_bij'
    (fun p hp => TupleSplit.join p.1 (fun _ : Fin 1 => p.2)
      (valid_one (z := fun _ => p.2) (mem_sigma.mp hp).2))
    (fun y _ => ⟨left y, right y 0⟩)
    (fun _ _ => mem_univ _) (fun y _ => mem_sigma.mpr ⟨mem_univ _, last_outside y⟩)
    ?_ ?_ ?_
  · rintro ⟨x, v⟩ _
    simp only [left_join, right_join]
  · intro y _
    have he : (fun _ : Fin 1 => right y 0) = right y := by
      funext j
      rw [show j = 0 from Subsingleton.elim _ _]
    simp only [he, join_parts]
  · intro p hp
    exact row_const (mem_sigma.mp hp).2 f

lemma av_bar (f : Tuple V (i + 1) → ℝ) : av (bar f) = av f := by
  unfold av bar
  rw [← sum_div, sum_extension, WordBall.label_card, WordBall.label_card,
    Nat.descFactorial_succ, Nat.cast_mul, mul_inv, div_eq_mul_inv]
  ring

omit [DecidableEq V] in
lemma denom_pos (hi : i < Fintype.card V) :
    0 < ((Fintype.card V-i : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)

omit [DecidableEq V] in
lemma av_left (hi : i < Fintype.card V) (f : Tuple V i → ℝ) :
    av (fun y : Tuple V (i + 1) => f (left y)) = av f := by
  classical
  rw [← av_bar]
  congr 1
  funext x
  have h (v : V) (hv : v ∈ outside x) :
      rowTest (fun y : Tuple V (i + 1) => f (left y)) x (fun _ => v) = f x := by
    rw [row_const hv, left_join]
  unfold bar
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, outside_size, mul_comm,
    mul_div_cancel_right₀ _ (denom_pos hi).ne']

lemma unit_bar (hi : i < Fintype.card V) {f : Tuple V (i + 1) → ℝ}
    (hf : unitTest f) : unitTest (bar f) := by
  intro x
  have hu (v : V) (hv : v ∈ outside x) :
      0 ≤ rowTest f x (fun _ => v) ∧ rowTest f x (fun _ => v) ≤ 1 := by
    rw [row_const hv]
    exact hf _
  unfold bar
  refine ⟨div_nonneg (sum_nonneg fun v hv => (hu v hv).1) (denom_pos hi).le,
    (div_le_iff₀ (denom_pos hi)).mpr ?_⟩
  calc
    _ ≤ ∑ _v ∈ outside x, (1 : ℝ) := sum_le_sum fun v hv => (hu v hv).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, outside_size, one_mul, mul_one]

/-- The centered given by `if z 0 ∈ outside x then rowTest f x z - bar f x else 0`. -/
def centered (f : Tuple V (i + 1) → ℝ) (x : Tuple V i) (z : Fin 1 → V) : ℝ :=
  if z 0 ∈ outside x then rowTest f x z - bar f x else 0

lemma centered_harmonic (hi : i < Fintype.card V) (f : Tuple V (i + 1) → ℝ)
    (x : Tuple V i) : harmonic prefixRow x (centered f x) := by
  constructor
  · intro z hz
    rw [centered, ite_eq_right (fun h => hz (valid_one h))]
  · intro z j
    have hu (y : V) : Function.update z j y = (fun _ => y) := by
      funext k
      rw [show k = j from Subsingleton.elim _ _, Function.update_self]
    simp only [centered, hu]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_sub_distrib,
      sum_const, nsmul_eq_mul, outside_size, bar, mul_div_cancel₀ _ (denom_pos hi).ne', sub_self]

lemma centered_bound (hi : i < Fintype.card V) {f : Tuple V (i + 1) → ℝ}
    (hf : unitTest f) (x : Tuple V i) (z : Fin 1 → V) : |centered f x z| ≤ 1 := by
  unfold centered
  split
  · rename_i hz
    have hb := unit_bar hi hf x
    unfold rowTest
    rw [dite_eq_left (valid_one hz)]
    have hf' := hf (TupleSplit.join x z (valid_one hz))
    exact abs_le.mpr ⟨by linarith only [hb.2, hf'.1], by linarith only [hb.1, hf'.2]⟩
  · simp

/-- Pointwise comparison of a full row with the averaged prefix row. -/
def Single (w : Prob V) (i : ℕ) (a : Tuple V i → ℝ) : Prop :=
  ∀ f : Tuple V (i + 1) → ℝ, unitTest f → ∀ y,
    |evalRow w y f - evalRow w (left y) (bar f)| ≤ a (left y)

theorem single {w : Prob V} {a : Tuple V i → ℝ} (hi : i < Fintype.card V)
    (hw : Envelope w i a) : Single w i a := by
  intro f hf y
  have h := hw (centered f) (centered_harmonic hi f) (centered_bound hi hf)
    (left y) (right y)
  have he : act (centered f) (left y) (right y) =
      fun g => f (onTuple (i + 1) g y) - bar f (onTuple i g (left y)) := by
    funext g
    unfold act centered
    rw [← left_act, ← right_act, ite_eq_left (last_outside _), row_full]
  rw [he, E_sub] at h
  exact h

end
end Ten

end

-- Sizes.lean
section

/-!
# Size of the layers in the one-point argument

A nonidentity element of the doubled ball fixes fewer than 49 percent
of the points. In particular a collision on any larger set is impossible.
We also record the elementary comparison of the fourth power of log n
with n for the two large-ball cases.
-/

namespace Ten
open Finset WordBall BoundaryDecay

theorem fixed_cap {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W : ℕ} (h : NoSmall S W)
    (g : Equiv.Perm V) (hg : g ∈ ball S (2 * W)) (hne : g ≠ 1) :
    (fixed g).card ≤ ⌊49 / 100 * (Fintype.card V : ℝ)⌋₊ := by
  have hm := h g hg hne
  have he := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => g v = v)
  rw [card_univ] at he
  change 51 * Fintype.card V < 100 * (univ.filter (fun v => ¬ g v = v)).card at hm
  have hlt : 100 * (fixed g).card < 49 * Fintype.card V := by
    unfold fixed
    omega
  have hr : 100 * ((fixed g).card : ℝ) < 49 * Fintype.card V := by exact_mod_cast hlt
  exact Nat.le_floor (by linarith only [hr])

theorem sizes {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {W : ℕ}
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hn : 2 ≤ Fintype.card V) (hT : 2 ≤ exponent S W)
    (m : ℕ) (hm : m = ⌊exponent S W - 1⌋₊) :
    m ≤ Fintype.card V ∧ (m : ℝ) ≤ 49 / 100 * (Fintype.card V : ℝ) ∧
      (m : ℝ) < exponent S W ∧ exponent S W ≤ (Fintype.card V : ℝ) := by
  have hcap (j : ℕ) (hj : j ≤ Fintype.card V) (hjt : (j : ℝ) < exponent S W) :
      (j : ℝ) ≤ 49 / 100 * (Fintype.card V : ℝ) :=
    (Nat.cast_le.mpr (le_fixed_cap hs (fixed_cap h) hn hj hjt)).trans
      (Nat.floor_le (by positivity))
  have hupper : exponent S W ≤ (Fintype.card V : ℝ) := by
    by_contra! he
    have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith only [hcap _ le_rfl he, hn']
  have hmt : (m : ℝ) < exponent S W := by
    rw [hm]
    exact (Nat.floor_le (by linarith only [hT])).trans_lt (sub_lt_self _ zero_lt_one)
  have hmn : m ≤ Fintype.card V := Nat.cast_le.mp (hmt.le.trans hupper)
  exact ⟨hmn, hcap m hmn hmt, hmt, hupper⟩

end Ten

end

-- SmallNums.lean
section
/-! Numeric bounds for the first range of Lemma 10. -/
namespace Ten
open Real

lemma tiny_exp {x A : ℝ} (ha : 0 < A) (hx : x ≤ -A) :
    exp x ≤ 1 / A := by
  rw [← neg_neg x, exp_neg,← one_div]
  exact one_div_le_one_div_of_le ha (by linarith only [hx, add_one_le_exp (-x)])

lemma pow_half (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (t : ℕ) :
    a ^ t ≤ exp ((t : ℝ) * (-1 / 2)) := by
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ ha (by linarith only [ha', add_one_le_exp (-1 / 2)]) _

lemma fixed_le {n F : ℝ} (hn : 0 < n) (hL : 100000000 ≤ log n)
    (hF : F ≤ n ^ ((999 : ℝ) / 1000)) : F ≤ n / 100 := by
  rw [rpow_def_of_pos hn] at hF
  calc
    F ≤ exp (log n * (999 / 1000)) := hF
    _ = n * exp (log n * (999 / 1000) - log n) := by
      rw [exp_sub, exp_log hn, mul_div_cancel₀ _ hn.ne']
    _ ≤ n * (1 / 100) :=
      mul_le_mul_of_nonneg_left (tiny_exp (by norm_num) (by linarith only [hL])) hn.le
    _ = n / 100 := by ring

lemma small_base {n m i : ℕ} {F T : ℝ} (hn : (1000 : ℝ) ≤ n)
    (hF : F ≤ (n : ℝ) / 100) (hF0 : 0 < F) (hmt : (m : ℝ) ≤ T - 1)
    (hmn : (m : ℝ) ≤ 49 / 100 * (n : ℝ)) (hi : i ≤ m) (hif : i ≤ ⌊F⌋₊) :
    ((((⌊F⌋₊-i : ℕ) : ℝ) + 1) / (((n-i : ℕ) : ℝ)-1) + (n : ℝ) ^ ((m : ℝ)-T) + 1 / 8 ≤
      (1 / 2 : ℝ) ^ 2) := by
  have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi
  have hin : i ≤ n := Nat.cast_le.mp (show (i : ℝ) ≤ n by linarith only [hi', hmn, hn])
  have hfrac : (((⌊F⌋₊-i : ℕ) : ℝ) + 1) / (((n-i : ℕ) : ℝ)-1) ≤ 1 / 16 := by
    rw [Nat.cast_sub hin]
    apply (div_le_iff₀ (by linarith only [hi', hmn, hn] : 0 < (n : ℝ)-i-1)).mpr
    have hle : ((⌊F⌋₊-i : ℕ) : ℝ) ≤ F := by
      rw [Nat.cast_sub hif]
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.floor_le hF0.le)
    linarith only [hle, hF, hi', hmn, hn]
  have hpow : (n : ℝ) ^ ((m : ℝ)-T) ≤ 1 / 16 := by
    calc
      _ ≤ (n : ℝ) ^ (-1 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith only [hn]) (by linarith only [hmt])
      _ ≤ 1 / 16 := by
        rw [rpow_neg_one,← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn])
  linarith only [hfrac, hpow]

lemma small_decay {m i D : ℕ} {F : ℝ}
    (hF : 0 < F) (hlog : 1 ≤ log F) (hm : 0 < (m : ℝ)) (hd : 2 ≤ D)
    (hd' : (m : ℝ) / 2 ≤ (D : ℝ) - 1) (hdlog : log F + 1024 ≤ (D : ℝ))
    (hgap : 10000 * log F ≤ ((m - i : ℕ) : ℝ)) :
    (max (2 * exp (-10 * D)) (LayerNorm.beta m i (D-2))) ^ 2 * F ^ 2 ≤ 1 / 256 := by
  rcases max_choice (2 * exp (-10 * D)) (LayerNorm.beta m i (D-2)) with he | he
  · rw [he]
    calc
      _ = 4 * exp (-10 * D + log F + (-10 * D + log F)) := by
        rw [exp_add, exp_add, exp_log hF]
        ring
      _ ≤ 4 * (1 / 1024) :=
        mul_le_mul_of_nonneg_left (tiny_exp (by norm_num)
          (by linarith only [hdlog, hlog])) (by norm_num)
      _ = _ := by norm_num
  · rw [he, LayerNorm.beta, sq_sqrt (by positivity)]
    have hhalf : max (1 - (((D-2 + 1 : ℕ) : ℝ) / m)) 0 ≤ 1 / 2 := by
      refine max_le ?_ (by norm_num)
      rw [Nat.cast_add, Nat.cast_sub hd, Nat.cast_one, Nat.cast_ofNat]
      have hh : 1 / 2 ≤ ((D : ℝ) - 2 + 1) / m :=
        (le_div_iff₀ hm).mpr (by linarith only [hd'])
      linarith only [hh]
    calc
      _ ≤ exp (((m-i : ℕ) : ℝ) * (-1 / 2)) * F ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_half _ (le_max_right _ _) hhalf _) (sq_nonneg _)
      _ = exp (((m-i : ℕ) : ℝ) * (-1 / 2) + (log F + log F)) := by
        rw [exp_add, exp_add, exp_log hF, sq]
      _ ≤ 1 / 256 := tiny_exp (by norm_num) (by linarith only [hgap, hlog])

lemma small_variance {m n : ℕ} {T F b : ℝ} (hn : (1 : ℝ) ≤ n) (hF : 1 ≤ F)
    (hmt : (m : ℝ) ≤ T - 1) (hb : b ^ 2 * F ^ 2 ≤ 1 / 256) :
    b ^ 2 * ((⌊F⌋₊:ℝ) + (n : ℝ) ^ ((1 : ℝ) + m-T)) ≤ (1 / F) * (1 / 8) ^ 2 := by
  have hf : 0 < F := by linarith only [hF]
  have hpow : (n : ℝ) ^ ((1 : ℝ) + m-T) ≤ 1 := by
    refine (rpow_le_rpow_of_exponent_le hn (show 1 + (m : ℝ)-T ≤ 0 by linarith only [hmt])).trans ?_
    rw [rpow_zero]
  calc
    _ ≤ b ^ 2 * (2 * F) := mul_le_mul_of_nonneg_left (by
      linarith only [Nat.floor_le hf.le, hpow, hF]) (sq_nonneg _)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hf]
      linarith only [hb]

lemma geometric_tail {q n : ℕ} {F : ℝ} (hn : (1 : ℝ) ≤ n)
    (hF : 0 < F) (hFn : F ≤ n) (hq : 100 * log n ≤ (q : ℝ)) :
    (1 / 2 : ℝ) ^ q * sqrt n ≤ 1 / F := by
  have hn0 : 0 < (n : ℝ) := by linarith only [hn]
  have hs : sqrt n ≤ (n : ℝ) :=
    sqrt_le_iff.mpr ⟨hn0.le, by nlinarith only [hn]⟩
  apply (le_div_iff₀ hF).mpr
  calc
    _ ≤ exp ((q : ℝ) * (-1 / 2)) * n * n :=
      mul_le_mul (mul_le_mul (pow_half _ (by norm_num) le_rfl q)
        hs (sqrt_nonneg _) (exp_pos _).le) hFn hF.le (by positivity)
    _ = exp ((q : ℝ) * (-1 / 2) + log n + log n) := by rw [exp_add, exp_add, exp_log hn0]
    _ ≤ 1 := exp_le_one_iff.mpr (by linarith only [hq, log_nonneg hn])

lemma small_total {n k q : ℕ} {F : ℝ}
    (hn : (1 : ℝ) ≤ n) (hL : 100000000 ≤ log n)
    (hF : 0 < F) (hF' : (log n) ^ 20 ≤ F) (hFn : F ≤ n)
    (hk : (k : ℝ) ≤ 5 * (log n) ^ 4) (hq : q = ⌈100 * log (n : ℝ)⌉₊) :
    (k : ℝ) * ((q : ℝ) * (1 / F) + (1 / 2 : ℝ) ^ q * sqrt n) ≤ 1 / 16 := by
  have hL1 : 1 ≤ log n := by linarith only [hL]
  have hq' : (q : ℝ) + 1 ≤ 102 * log n := by
    rw [hq]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 100 * log (n : ℝ) by linarith only [hL])
    linarith only [hL, hceil]
  have hprod : (k : ℝ) * ((q : ℝ) + 1) ≤ F / 16 := by
    calc
      _ ≤ (5 * (log n) ^ 4) * (102 * log n) := mul_le_mul hk hq' (by positivity) (by positivity)
      _ = (8160 / 16) * (log n) ^ 5 := by ring
      _ ≤ (log n / 16) * (log n) ^ 5 :=
        mul_le_mul_of_nonneg_right (by linarith only [hL]) (pow_nonneg (log_nonneg hn) _)
      _ = (log n) ^ 6 / 16 := by ring
      _ ≤ F / 16 :=
        div_le_div_of_nonneg_right ((pow_le_pow_right₀ hL1 (by decide : 6 ≤ 20)).trans hF')
          (by norm_num)
  have hqceil : 100 * log n ≤ (q : ℝ) := by
    rw [hq]
    exact Nat.le_ceil _
  have htail := geometric_tail hn hF hFn hqceil
  calc
    _ ≤ (k : ℝ) * ((q : ℝ) * (1 / F) + 1 / F) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl htail) (Nat.cast_nonneg _)
    _ = ((k : ℝ) * ((q : ℝ) + 1)) / F := by ring
    _ ≤ 1 / 16 := (div_le_iff₀ hF).mpr (by linarith only [hprod])

/-- In the first range one may use the same three parameters at every prefix.
The square of the contraction is at most 1/4, and a 1/F exceptional mass
already suffices for the entire product. -/
theorem small_nums {n : ℕ} (hn : 2 ≤ n) (hL : 100000000 ≤ log (n : ℝ))
    {T F : ℝ} (hT : 100000 * log (n : ℝ) ≤ T) (hT' : T ≤ 5 * (log (n : ℝ)) ^ 4)
    (hF : (log (n : ℝ)) ^ 20 ≤ F) (hF' : F ≤ (n : ℝ) ^ ((999 : ℝ) / 1000))
    {m D k q i : ℕ} (hm : m = ⌊T - 1⌋₊) (hD : D = ⌊(1 - WordBall.eta) * T⌋₊)
    (hk : k = m - ⌈10000 * log F⌉₊) (hq : q = ⌈100 * log (n : ℝ)⌉₊)
    (hd : 2 ≤ D) (hmn : (m : ℝ) ≤ 49 / 100 * (n : ℝ)) (hmF : m ≤ ⌊F⌋₊)
    (hi : i < k) :
    ∃ p δ r : ℝ, 0 < δ ∧ 0 ≤ r ∧
      (((⌊F⌋₊-i : ℕ) : ℝ) + 1) / (((n-i : ℕ) : ℝ)-1) + (n : ℝ) ^ ((m : ℝ)-T) + δ ≤ r ^ 2 ∧
      (max (2 * exp (-10 * D)) (LayerNorm.beta m i (D-2))) ^ 2 *
        ((⌊F⌋₊:ℝ) + (n : ℝ) ^ ((1 : ℝ) + m-T)) ≤ p * δ ^ 2 ∧
      (k : ℝ) * ((q : ℝ) * p + r ^ q * sqrt n) ≤ 1 / 16 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith only [hn2]
  have hn1 : (1 : ℝ) ≤ n := by linarith only [hn2]
  have hn' : (1000 : ℝ) ≤ n := by linarith only [hL, log_le_sub_one_of_pos hn0]
  have hLF : log n ≤ F := by
    have hh := pow_le_pow_right₀ (show 1 ≤ log n by linarith only [hL]) (by decide : 1 ≤ 20)
    rw [pow_one] at hh
    exact hh.trans hF
  have hf : 0 < F := by linarith only [hL, hLF]
  have hf' : 1 ≤ F := by linarith only [hL, hLF]
  have hfixed := fixed_le hn0 hL hF'
  have hFn : F ≤ n := by linarith only [hfixed, hn0]
  have hlog : 1 ≤ log F :=
    (le_log_iff_exp_le hf).mpr (by linarith only [hL, hLF, exp_one_lt_three])
  have hmt : (m : ℝ) ≤ T-1 := by
    rw [hm]
    exact Nat.floor_le (by linarith only [hL, hT])
  have hkm : k ≤ m := by rw [hk]; exact Nat.sub_le _ _
  have him : i ≤ m := hi.le.trans hkm
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hdl : (1-WordBall.eta) * T < (D : ℝ) + 1 := by rw [hD]; exact Nat.lt_floor_add_one _
  unfold WordBall.eta at hdl
  have hd' : (m : ℝ) / 2 ≤ (D : ℝ)-1 := by linarith only [hdl, hmt, hT, hL]
  have hdlog : log F + 1024 ≤ (D : ℝ) := by
    linarith only [hdl, hT, hL, log_le_log hf hFn]
  have hgap : 10000 * log F ≤ ((m-i : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  refine ⟨1 / F, 1 / 8, 1 / 2, by norm_num, by norm_num,?_,?_,?_⟩
  · exact small_base hn' hfixed hf hmt hmn him (him.trans hmF)
  · exact small_variance hn1 hf' hmt (small_decay hf hlog hmpos hd hd' hdlog hgap)
  · have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    exact small_total hn1 hL hf hF hFn (by linarith only [hkm', hmt, hT']) hq

end Ten

end

end BabaiDiameter
