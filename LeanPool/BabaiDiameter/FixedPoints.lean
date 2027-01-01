/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.TupleWeights

/-! # Boundary decay with a variable base
This strengthens the insertion argument of BoundaryDecay to a rate d.
-/

@[expose] public section

namespace BabaiDiameter

-- PolyManyBoundary
section


namespace PolyDiam.ManyStep.Variable

open Finset Equiv BoundaryDecay
noncomputable section

variable {α : Type} [DecidableEq α] {θ d : ℝ}

/-- The fee given by `θ ^ (boundary w S).card`. -/
def fee (θ : ℝ) (w : Perm α) (S : Finset α) := θ ^ (boundary w S).card

lemma fee_nn (hθ : 0 < θ) (w : Perm α) (S : Finset α) : 0 ≤ fee θ w S := by
  unfold fee
  positivity

lemma unit (hθ : 0 < θ) (hθ' : θ ≤ 1) (w : Perm α) (S : Finset α) (z : α) (hz : z ∉ S) :
    fee θ w (insert z S) ≤
      (θ + (if w z = z then 1 else 0) + (if z ∈ touch w S then θ⁻¹ else 0)) *
      fee θ w S := by
  have hp := fee_nn hθ w S
  by_cases hb : z ∈ touch w S
  · simp only [hb,↓reduceIte]
    refine le_trans (b := θ⁻¹ * fee θ w S) ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by split <;> positivity)) hp)
    have sub : boundary w S ⊆ insert z (boundary w (insert z S)) := by
      intro y hy
      obtain ⟨h, hs⟩ := mem_sdiff.mp hy
      by_cases he : y = z
      · exact mem_insert.mpr (.inl he)
      exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨image_mono w (subset_insert _ _) h,
        fun hh => (mem_insert.mp hh).elim he hs⟩))
    have hc := (card_le_card sub).trans (card_insert_le _ _)
    have h := pow_le_pow_of_le_one hθ.le hθ' hc
    rw [pow_succ] at h
    exact (le_inv_mul_iff₀ hθ).mpr ((mul_comm _ _).le.trans h)
  have hn : w z ∉ boundary w S := by
    intro h
    obtain ⟨x, hx, he⟩ := mem_image.mp (mem_sdiff.mp h).1
    exact hz (w.injective he ▸ hx)
  unfold fee
  rw [untouched w S z hb]
  by_cases he : w z = z
  · simp only [hb, he, ↓reduceIte]
    unfold fee at hp
    nlinarith only [hθ, hp]
  · simp only [hb, he, ↓reduceIte, card_insert_of_notMem hn, pow_succ]
    exact le_of_eq (by ring)

variable [Fintype α]

/-- The window data used by `Variable`, carrying `pos`, `unit`, `nn`, `step`, `size`. -/
structure Window (w : Perm α) (s : ℕ) (θ d : ℝ) : Prop where
  pos : 0 < θ
  unit : θ ≤ 1
  nn : 0 ≤ d
  step : (Fintype.card α : ℝ) * θ + PolyDiam.fixed w + 2 * s * θ⁻¹ ≤ ((Fintype.card α : ℝ)-s) * d
  size : 2 * s ≤ Fintype.card α
  fill : (s : ℝ) ≤ θ * ((Fintype.card α : ℝ)-2 * s)

variable {w : Perm α} {s : ℕ}

lemma Window.mono (h : Window w s θ d) {j : ℕ} (hj : j ≤ s) : Window w j θ d := by
  have h' : (j : ℝ) ≤ s := by exact_mod_cast hj
  refine ⟨h.pos, h.unit, h.nn,?_, by have := h.size; omega,?_⟩
  · linarith only [h.step, mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr h.pos.le),
      mul_le_mul_of_nonneg_right h' h.nn]
  · linarith only [h.fill, h', mul_le_mul_of_nonneg_left h' h.pos.le]

lemma one_step (S : Finset α) (h : Window w S.card θ d) :
    (∑ z ∈ univ \ S, fee θ w (insert z S)) ≤
      ((univ \ S).card : ℝ) * (d * fee θ w S) := by
  let L := univ \ S
  have hf : (L.filter fun z => w z = z).card ≤ PolyDiam.fixed w :=
    card_le_card (filter_subset_filter _ (subset_univ L))
  have ht : (L.filter fun z => z ∈ touch w S).card ≤ S.card + S.card := by
    have hs : (L.filter fun z => z ∈ touch w S) ⊆ touch w S :=
      fun _ h => (mem_filter.mp h).2
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le
      card_image_le))
  have hc : L.card = Fintype.card α - S.card := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have hh : (∑ z ∈ L, (θ + (if w z = z then 1 else 0) +
      (if z ∈ touch w S then θ⁻¹ else 0))) ≤ L.card * d := by
    have hL : (L.card : ℝ) = Fintype.card α - (S.card : ℝ) := by
      rw [hc, Nat.cast_sub (card_le_univ _)]
    have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
      (inv_nonneg.mpr h.pos.le)
    push_cast at h₁
    simp only [sum_add_distrib,← sum_filter, sum_const, nsmul_eq_mul, hL]
    linarith only [h.step, h₁, (Nat.cast_le (α := ℝ)).mpr hf,
      mul_nonneg (Nat.cast_nonneg S.card) h.pos.le]
  refine (sum_le_sum (s := L) fun z hz => unit h.pos h.unit w S z (mem_sdiff.mp hz).2).trans ?_
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (fee_nn h.pos w S)

theorem decay (h : Window w s θ d) :
    (∑ S ∈ (univ : Finset α).powersetCard s, fee θ w S) ≤
      (((univ : Finset α).powersetCard s).card : ℝ) * d ^ s := by
  let U : Finset α := univ
  induction s with
  | zero => simp [fee, boundary]
  | succ s ih =>
    specialize ih (h.mono (Nat.le_succ _))
    have count := DeletionStep.count_edges U s
    have hpos : 0 < ((s + 1 : ℕ) : ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ = ∑ S ∈ U.powersetCard (s + 1), ∑ _z ∈ S, fee θ w S := by
        rw [mul_sum]
        apply sum_congr rfl
        intro S hs
        rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hs).2]
      _ = ∑ R ∈ U.powersetCard s, ∑ z ∈ U \ R, fee θ w (insert z R) :=
        DeletionStep.incidence U s (fun S _ => fee θ w S)
      _ ≤ ∑ R ∈ U.powersetCard s, ((U.card - s : ℕ) : ℝ) * (d * fee θ w R) := by
        apply sum_le_sum
        intro R hr
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hr
        have h := one_step R (h.mono (by omega))
        change ((∑ z ∈ U \ R, fee θ w (insert z R)) ≤
          ((U \ R).card : ℝ) * (d * fee θ w R)) at h
        rw [card_sdiff_of_subset hsub, hcard] at h
        exact h
      _ ≤ ((U.card - s : ℕ) : ℝ) * (d * (((U.powersetCard s).card : ℝ) * d ^ s)) := by
        rw [← mul_sum, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih h.nn) (by positivity)
      _ = _ := by
        change _ = ((s + 1 : ℕ) : ℝ) * (((U.powersetCard (s + 1)).card : ℝ) * d ^ (s + 1))
        rw [pow_succ, ← mul_assoc ((s + 1 : ℕ) : ℝ), mul_comm ((s + 1 : ℕ) : ℝ), count]
        ring

end
end PolyDiam.ManyStep.Variable

end

-- PolyManyPattern
section

/-! # Filling a pattern with variable harmonic decay -/
namespace PolyDiam.ManyStep.Variable

open Finset Equiv BoundaryDecay HarmonicFill PatternDecay
noncomputable section

variable {α κ ι J Ω : Type} [DecidableEq α] [Fintype α] [DecidableEq κ] [Fintype κ]
  [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] {θ : ℝ}

lemma ratio (hθ : 0 < θ) (m k : ℕ) (hm : k ≤ m) (hk : (k : ℝ) ≤ θ * (m - k : ℝ)) :
    (k.factorial : ℝ) / m.descFactorial k ≤ θ ^ k := by
  have hp : 0 < (m.descFactorial k : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm)
  rw [div_le_iff₀ hp]
  calc
    _ ≤ (k : ℝ) ^ k := by exact_mod_cast k.factorial_le_pow
    _ ≤ (θ * (m-k : ℝ)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hk _
    _ = θ ^ k * ((m-k : ℝ)) ^ k := mul_pow _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Nat.cast_sub hm]
      norm_cast
      exact (Nat.pow_le_pow_left (by omega : m-k ≤ m + 1-k) k).trans
        (Nat.pow_sub_le_descFactorial m k)

theorem conditional {Y : Finset α} {f : (ι → α) → ℝ}
    (hf : Harmonic f) (hs : Supported Y f) (hθ : 0 < θ)
    (m : ℕ) (hm : Fintype.card ι ≤ m)
    (hk : (Fintype.card ι : ℝ) ≤ θ * (m - Fintype.card ι : ℝ)) :
    ∑ x, (outside Y f x / (m.descFactorial (Fintype.card ι) : ℝ)) ^ 2 ≤
      (θ ^ Fintype.card ι) ^ 2 * ∑ x, f x ^ 2 := by
  let k := Fintype.card ι
  let d : ℝ := m.descFactorial k
  calc
    _ = (∑ x, outside Y f x ^ 2) / d ^ 2 := by simp only [k, d, div_pow, sum_div]
    _ ≤ ((k.factorial : ℝ) ^ 2 * ∑ x, f x ^ 2) / d ^ 2 :=
        div_le_div_of_nonneg_right (outside_sq_le hf hs) (sq_nonneg _)
    _ = ((k.factorial : ℝ) / d) ^ 2 * ∑ x, f x ^ 2 := by rw [div_pow, div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (ratio hθ m k hm hk) 2)
      (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq J] in
theorem pattern_bound {f : (κ → α) → ℝ} (hf : Harmonic f)
    (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (inp out : J ⊕ ι ≃ κ)
    (hθ : 0 < θ)
    (hm : Fintype.card ι ≤ Fintype.card α - Fintype.card κ)
    (hk : (Fintype.card ι : ℝ) ≤ θ * (((Fintype.card α - Fintype.card κ : ℕ) : ℝ) - Fintype.card
      ι)) :
    ∑ x, pattern inp out f x ^ 2 ≤
      (θ ^ Fintype.card ι) ^ 2 * ∑ x, f x ^ 2 := by
  classical
  rw [← (splitTuple inp α).symm.sum_comp (fun x => pattern inp out f x ^ 2),
      ← (splitTuple out α).symm.sum_comp (fun x => f x ^ 2),
      Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro y _
  simpa only [pattern, Equiv.apply_symm_apply, row] using
    conditional (row_harmonic hf out y) (row_supported hz out y) hθ _ hm hk

theorem blended {f : (κ → α) → ℝ} (hf : Harmonic f)
    (hz : ∀ x, f x ≠ 0 → Function.Injective x)
    (S : Finset Ω) (hne : S.Nonempty) (k : Ω → ℕ)
    (inp out : ∀ ω, Fin (Fintype.card κ - k ω) ⊕ Fin (k ω) ≃ κ)
    {d : ℝ} {w : Perm α} (h : Window w (Fintype.card κ) θ d)
    (hm : ∀ ω ∈ S, k ω ≤ Fintype.card κ)
    (C : ℝ) (hc : ∑ ω ∈ S, θ ^ k ω ≤ (S.card : ℝ) * C) :
    ∑ x, ((∑ ω ∈ S, pattern (inp ω) (out ω) f x) / (S.card : ℝ)) ^ 2 ≤
      C ^ 2 * ∑ x, f x ^ 2 := by
  let g := fun ω => pattern (inp ω) (out ω) f
  let c := fun ω => θ ^ k ω
  have hb (ω : Ω) (hω : ω ∈ S) :
      ∑ x, g ω x ^ 2 ≤ c ω ^ 2 * ∑ x, f x ^ 2 := by
    have hs := h.size
    have hm' := hm ω hω
    have h₁ : Fintype.card (Fin (k ω)) ≤ Fintype.card α - Fintype.card κ := by
      rw [Fintype.card_fin]
      omega
    have h₂ : (Fintype.card (Fin (k ω)) : ℝ) ≤
        θ * (((Fintype.card α - Fintype.card κ : ℕ) : ℝ)-Fintype.card (Fin (k ω))) := by
      rw [Fintype.card_fin, Nat.cast_sub (by omega)]
      have h₀ : (k ω : ℝ) ≤ Fintype.card κ := Nat.cast_le.mpr hm'
      linarith only [h.fill, h₀, mul_le_mul_of_nonneg_left h₀ h.pos.le]
    simpa only [Fintype.card_fin] using pattern_bound hf hz (inp ω) (out ω) h.pos h₁ h₂
  have hc0 (ω : Ω) (_ : ω ∈ S) : 0 ≤ c ω := pow_nonneg h.pos.le _
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hC : (∑ ω ∈ S, c ω) / (S.card : ℝ) ≤ C := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact hc
  have hR : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = (∑ x, (∑ ω ∈ S, g ω x) ^ 2) / (S.card : ℝ) ^ 2 := by
      simp only [g, div_pow]
      rw [← sum_div]
    _ ≤ ((∑ ω ∈ S, c ω) ^ 2 * ∑ x, f x ^ 2) / (S.card : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mixture_sq_le S g c _ hc0 hR hb) (sq_nonneg _)
    _ = ((∑ ω ∈ S, c ω) / (S.card : ℝ)) ^ 2 * ∑ x, f x ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (sum_nonneg hc0) hpos.le) hC 2) hR

end
end PolyDiam.ManyStep.Variable

end

-- PolyManyConj
section

/-! # Conjugating a sparse fixed-point permutation on harmonic rows -/
namespace PolyDiam.ManyStep.Variable
open Finset Equiv BoundaryDecay HarmonicFill PatternDecay Conjugation
noncomputable section
variable {α κ Ω O : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [Fintype Ω] [Fintype O] {θ d : ℝ}

theorem ordered_fee (w : Equiv.Perm α) (s : ℕ)
    (h : Window w s θ d) :
    (∑ p : Layer α s × O, fee θ w p.1.val) ≤
      (Fintype.card (Layer α s × O) : ℝ) * d ^ s := by
  have base : (∑ A : Layer α s, fee θ w A.val) ≤
      (Fintype.card (Layer α s) : ℝ) * d ^ s := by
    have h := decay h
    rw [← sum_attach _ (fee θ w)] at h
    simpa only [Layer, Fintype.card_coe, univ_eq_attach] using h
  rw [Fintype.sum_prod_type_right]
  change (∑ _ : O, ∑ A : Layer α s, fee θ w A.val) ≤ _
  rw [sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card (Layer α s) : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left base (by positivity)

omit [Fintype O] in
theorem patterns [Finite O] [Nonempty O] (w : Equiv.Perm α)
    (h : Window w (Fintype.card κ) θ d)
    (e : Ω ≃ Layer α (Fintype.card κ) × O) (k : Ω → ℕ)
    (hk : ∀ a, k a = (boundary w (e a).1.val).card)
    (inp out : ∀ a, Slots κ (k a) ≃ κ)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ x, f x ≠ 0 → Function.Injective x) :
    (∑ x : κ ↪ α, ((∑ a, pattern (inp a) (out a) f x) / (Fintype.card Ω : ℝ)) ^ 2) ≤
      (d ^ Fintype.card κ) ^ 2 * ∑ x : κ ↪ α, f x ^ 2 := by
  let := Fintype.ofFinite O
  have hs : Nonempty (Layer α (Fintype.card κ)) := layer_nonempty (by have := h.size; omega)
  have hne : (univ : Finset Ω).Nonempty := by
    obtain ⟨A⟩ := hs
    exact ⟨e.symm (A, Classical.arbitrary O), mem_univ _⟩
  have hm (a : Ω) (_ : a ∈ (univ : Finset Ω)) : k a ≤ Fintype.card κ := by
    rw [hk]
    exact boundary_le w (e a).1
  have hw : (∑ a, θ ^ k a) ≤
      ((univ : Finset Ω).card : ℝ) * d ^ Fintype.card κ := by
    rw [card_univ, Fintype.card_congr e]
    refine le_trans ?_ (ordered_fee (O := O) w _ h)
    rw [← e.sum_comp (fun p => fee θ w p.1.val)]
    exact le_of_eq (sum_congr rfl (fun a _ => by rw [hk]; rfl))
  have bound := blended hf hz univ hne k inp out h hm _ hw
  rw [card_univ] at bound
  exact restrict_sq_le f (fun x => (∑ a, pattern (inp a) (out a) f x) /
    (Fintype.card Ω : ℝ)) _ hz bound

theorem conj_sq (w : Equiv.Perm α)
    (h : Window w (Fintype.card κ) θ d)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ x : κ ↪ α, (conjugateMean w f x) ^ 2) ≤
      (d ^ Fintype.card κ) ^ 2 * ∑ x : κ ↪ α, f x ^ 2 := by
  choose inp out hord using (overlap_orderings (κ := κ) w)
  refine le_trans ?_ (patterns w h tupleEquiv
    (fun X => (boundary w (entries X)).card) (fun X => by rw [tupleEquiv_entries]) inp out hf hz)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [mean_eq w x inp out hord hz]

theorem conjugation (w : Equiv.Perm α)
    (h : Window w (Fintype.card κ) θ d)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ x : κ ↪ α, f x * conjugateMean w f x) ≤
      d ^ Fintype.card κ * ∑ x : κ ↪ α, f x ^ 2 := by
  have he : 0 ≤ ∑ x : κ ↪ α, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg h.nn _) he)
  exact (sum_mul_sq_le_sq_mul_sq univ (fun x : κ ↪ α => f x) (conjugateMean w f)).trans
    ((mul_le_mul_of_nonneg_left (conj_sq w h hf hz) he).trans_eq (by ring))

end
end PolyDiam.ManyStep.Variable

end

-- PolyManyRestricted
section

/-! # Restricting the uniform comparison to the complement of the prefix -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Variable
open _root_.BabaiDiameter.Complement InvariantEntries RestrictedQuotient Conjugation

variable {V : Type} [Fintype V] [DecidableEq V] {i s : ℕ}
  (P : Tuple V i) (g w : Perm V) (v : Row V s)

lemma lifted_sum (x : Tuple V i) (v : (Fin s → V) → ℝ)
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

/-- The ext given by `Perm.subtypeCongr (p := fun x => x ∈ outside P) h (Equiv.refl _)`. -/
def ext (h : Perm ↥(outside P)) : Perm V :=
  Perm.subtypeCongr (p := fun x => x ∈ outside P) h (Equiv.refl _)

lemma ext_fixes (h : Perm ↥(outside P)) : onTuple i (ext P h) P = P := by
  refine Function.Embedding.ext fun j => ?_
  have h' : P j ∉ outside P := fun hh => (mem_outside.mp hh) j rfl
  exact Perm.subtypeCongr.right_apply h (Equiv.refl _) h'

lemma ext_moves (h : Perm ↥(outside P)) (x : ↥(outside P)) :
    ext P h x.val = (h x).val := Perm.subtypeCongr.left_apply_subtype h (Equiv.refl _) x

lemma moved (hg : ∀ j, w (g (P j)) = g (P j)) (h : Perm ↥(outside P))
    (x : Fin s ↪ ↥(outside P)) :
    v (postperm (Fin s) ((g * ext P h)⁻¹ * w * (g * ext P h)) (lift P x)) =
      restrict P v (conjugate (perm P g w 1) h x) := by
  apply congrArg v
  funext j
  change (g * ext P h).symm (w ((g * ext P h) (x j).val)) =
    (h.symm (perm P g w 1 (h (x j)))).val
  rw [Equiv.symm_apply_eq, Perm.mul_apply, Perm.mul_apply, ext_moves, ext_moves, apply_symm_apply]
  exact (perm_eq P g w 1 hg _ _).mp rfl

lemma avg_corr (hg : ∀ j, w (g (P j)) = g (P j))
    (hv : PrefixMixing.harmonic prefixRow P v) :
    Mean.uniform.E (fun h : Perm ↥(outside P) =>
      corr v v ((g * ext P h)⁻¹ * w * (g * ext P h))) =
    ∑ x : Fin s ↪ ↥(outside P), restrict P v x *
      conjugateMean (perm P g w 1) (restrict P v) x := by
  have h (u : Perm ↥(outside P)) :
      corr v v ((g * ext P u)⁻¹ * w * (g * ext P u)) =
      ∑ x : Fin s ↪ ↥(outside P), restrict P v x *
        restrict P v (conjugate (perm P g w 1) u x) := by
    rw [corr, lifted_sum P v hv _ (by intro z hz; rw [hz, zero_mul])]
    exact sum_congr rfl fun x _ => by rw [moved P g w v hg]; rfl
  simp only [h, Mean.through, Mean.left, Mean.all, conjugateMean]

omit [DecidableEq V] in
lemma corr_le (v : Row V s) (h : Perm V) : corr v v h ≤ energy v := by
  have he : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ he
  refine (sum_mul_sq_le_sq_mul_sq univ v (fun z => v (postperm (Fin s) h z))).trans_eq ?_
  rw [Equiv.sum_comp (postperm (Fin s) h) (fun z => v z ^ 2), _root_.sq]
  rfl

lemma avg_bound {θ d q : ℝ} (hg : ∀ j, w (g (P j)) = g (P j))
    (hv : PrefixMixing.harmonic prefixRow P v)
    (hh : (fixed w : ℝ) ≤ q → Window (perm P g w 1) s θ d) :
    Mean.uniform.E (fun h : Perm ↥(outside P) =>
      corr v v ((g * ext P h)⁻¹ * w * (g * ext P h))) ≤
      (if (fixed w : ℝ) ≤ q then d ^ s else 1) * energy v := by
  split
  next h =>
    rw [avg_corr _ _ _ _ hg hv]
    have h' : Window (perm P g w 1) (Fintype.card (Fin s)) θ d := by
      rw [Fintype.card_fin]; exact hh h
    simpa only [Fintype.card_fin, Complement.sq_eq hv, PrefixMixing.sq, energy] using
      conjugation _ h' (Complement.harmonic hv) (Complement.support hv)
  next =>
    rw [one_mul]
    exact Mean.bounded _ fun h => corr_le _ _

end Variable
end
end PolyDiam.ManyStep

end

-- PolyManySharp
section

/-! # The uniform comparison test, with the exact probability of prefix membership -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Variable
open _root_.BabaiDiameter.Complement RestrictedQuotient

variable {V : Type} [Fintype V] [DecidableEq V] {i s : ℕ}
  (P : Tuple V i) (v : Row V s) (w : Perm V) (H : Finset V)

lemma extra :
    test (Prob.unif V) H w P v =
    (Mean.law (Prob.unif V)).E fun g => gate H (onTuple i g P) *
      Mean.uniform.E (fun h : Perm ↥(outside P) =>
        corr v v ((g * ext P h)⁻¹ * w * (g * ext P h))) := by
  simp only [← Mean.left]
  rw [Mean.swap]
  symm
  refine Eq.trans ?_ (Mean.const (Mean.uniform (X := Perm ↥(outside P))) _)
  apply Mean.congr
  intro h
  refine Fintype.sum_equiv (Equiv.mulRight (ext P h)) _ _ fun g => ?_
  change (Mean.law (Prob.unif V)).w g * _ =
    (Mean.law (Prob.unif V)).w (g * ext P h) * (gate H (onTuple i (g * ext P h) P) * _)
  rw [mov, ext_fixes]
  rfl

lemma sharp {θ d q : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hd : 0 ≤ d)
    (hi : i ≤ Fintype.card V) (hs : i + 2 * s ≤ Fintype.card V)
    (hfill : (s : ℝ) ≤ θ * ((Fintype.card V : ℝ) - i - 2 * s))
    (hstep : (Fintype.card V : ℝ) * θ + q + 2 * s * θ⁻¹ ≤ ((Fintype.card V : ℝ) - i - s) * d) :
    Sharp V i s q (d ^ s) := by
  intro H w hw P v hv
  rw [extra,← unif_gate H P,← Mean.right,← Mean.right]
  refine Mean.mono _ fun g => ?_
  rw [mul_assoc]
  by_cases hg : ∀ j, g (P j) ∈ H
  · have hh : ∀ j, w (g (P j)) = g (P j) := fun j => hw _ (hg j)
    apply mul_le_mul_of_nonneg_left _ (gate_range H (onTuple i g P)).1
    refine avg_bound (θ := θ) _ _ _ _ hh hv (fun hf => ?_)
    have h : fixed (perm P g w 1) + i = fixed w := fixed_count P g w 1 hh
    have h' : (fixed (perm P g w 1) : ℝ) ≤ q :=
      (Nat.cast_le.mpr (by omega : fixed (perm P g w 1) ≤ fixed w)).trans hf
    refine ⟨hθ, hθ', hd,?_,?_,?_⟩
    · rw [Complement.card, Nat.cast_sub hi]
      linarith only [hstep, h', mul_nonneg (Nat.cast_nonneg i) hθ.le]
    · rw [Complement.card]
      omega
    · rw [Complement.card, Nat.cast_sub hi]
      exact hfill
  have he : gate H (onTuple i g P) = 0 := by
    have h : ¬∀ j, onTuple i g P j ∈ H := hg
    simp only [gate, h,↓reduceIte]
  simp only [he, zero_mul, le_refl]

end Variable
end
end PolyDiam.ManyStep

end

-- PolyManySharpNums
section

/-! # Explicit decay with as few as half a logarithmic unit of saving -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Variable

theorem rate_aux {n b : ℝ} (hn : 1 ≤ n)
    (hb' : b ≤ 1) (hs : 1 / 2 ≤ b * log n) (hn' : (100 : ℝ) ≤ n ^ ((1 : ℝ) / 10)) :
    n ^ (1-b) ≤ 19 / 20 * n * n ^ (-b / 30) ∧ 100 ≤ n ^ ((1 : ℝ) / 5) * n ^ (-b / 30) := by
  have hn₀ : 0 < n := lt_of_lt_of_le zero_lt_one hn
  constructor
  · have h₀ : 20 / 19 ≤ n ^ (b-b / 30) := by
      rw [Real.rpow_def_of_pos hn₀]
      exact le_trans (by linarith only [hs]) (Real.add_one_le_exp _)
    have h := mul_le_mul_of_nonneg_left h₀ (Real.rpow_nonneg hn₀.le (1-b))
    rw [← Real.rpow_add hn₀, show 1-b + (b-b / 30) = 1 + (-b / 30) by ring,
      Real.rpow_add hn₀, Real.rpow_one] at h
    linarith only [h]
  · rw [← Real.rpow_add hn₀]
    exact hn'.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hb']))

theorem step_aux {x n d a i s : ℝ} (hx : 1 ≤ x) (hN : 5 * x ^ 3 ≤ n)
    (hd : 0 < d) (hd' : d ≤ 1) (hh : 100 ≤ x * d) (ha : a ≤ 19 / 20 * n * d)
    (hi : i ≤ x) (hs : s ≤ x) :
    i + 2 * s ≤ n ∧ s ≤ x⁻¹ * (n-i-2 * s) ∧
    n * x⁻¹ + a + 2 * s * (x⁻¹)⁻¹ ≤ (n-i-s) * d := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hx₁ : x ≤ x ^ 2 := by nlinarith only [hx]
  have hn : 5 * x ^ 2 ≤ n := by linarith only [hN, pow_le_pow_right₀ hx (by decide : 2 ≤ 3)]
  have h₀ : 2 * x ≤ n * x⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hx₀]
    linarith only [hn, sq_nonneg x]
  have h₁ : 2 * x ^ 2 ≤ n * x⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hx₀]
    linarith only [hN, show 0 ≤ x ^ 3 by positivity]
  have h₂ : 100 * (n * x⁻¹) ≤ n * d := by
    rw [mul_left_comm,← div_eq_mul_inv]
    have h₃ : 100 / x ≤ d := (div_le_iff₀ hx₀).mpr (by linarith only [hh])
    exact mul_le_mul_of_nonneg_left h₃ (by linarith only [hn, sq_nonneg x])
  refine ⟨by linarith only [hx₁, hn, hi, hs, sq_nonneg x],?_,?_⟩
  · rw [le_inv_mul_iff₀ hx₀]
    linarith only [hx₁, hn, hi, hs, mul_le_mul_of_nonneg_left hs hx₀.le, sq_nonneg x]
  · rw [inv_inv]
    have h₃ := mul_le_mul_of_nonneg_right (add_le_add hi hs) hd.le
    have h₄ := mul_le_mul_of_nonneg_left hd' hx₀.le
    linarith only [ha, h₀, h₁, h₂, h₃, h₄, mul_le_mul_of_nonneg_right hs hx₀.le, sq_nonneg x]

theorem sharp_rate {V : Type} [Fintype V] [DecidableEq V] {b : ℝ} {i s : ℕ}
    (hn : 1 ≤ (Fintype.card V : ℝ)) (hb : 0 < b) (hb' : b ≤ 1)
    (hsave : 1 / 2 ≤ b * log (Fintype.card V))
    (hn' : (100 : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 10))
    (hi : (i : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 5))
    (hs : (s : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 5)) :
    Sharp V i s ((Fintype.card V : ℝ) ^ (1-b))
      ((Fintype.card V : ℝ) ^ (-b / 30 * s)) := by
  let n := (Fintype.card V : ℝ)
  have hn₀ : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hx : 1 ≤ n ^ ((1 : ℝ) / 5) := Real.one_le_rpow hn (by norm_num)
  have hN : 5 * (n ^ ((1 : ℝ) / 5)) ^ 3 ≤ n := by
    rw [← Real.rpow_mul_natCast hn₀.le]
    refine le_trans (mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (5 : ℝ) ≤ 100) hn') (by positivity)) ?_
    rw [← Real.rpow_add hn₀]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num :
      (1 : ℝ) / 10 + 1 / 5 * ((3 : ℕ) : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hd : 0 < n ^ (-b / 30) := Real.rpow_pos_of_pos hn₀ _
  have hd' : n ^ (-b / 30) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith only [hb])
  obtain ⟨ha, hh⟩ := rate_aux hn hb' hsave hn'
  obtain ⟨h₀, h₁, h₂⟩ := step_aux hx hN hd hd' hh ha hi hs
  rw [Real.rpow_mul_natCast hn₀.le]
  have h : i + 2 * s ≤ Fintype.card V := by unfold n at h₀; exact_mod_cast h₀
  exact sharp (inv_pos.mpr (by positivity)) (inv_le_one_of_one_le₀ hx) hd.le
    (by omega) h h₁ h₂

end Variable
end
end PolyDiam.ManyStep

end

-- PolyManyRegular
section

/-! # Density increment for independent intersections -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Regular

variable {V X : Type} [Fintype V] [DecidableEq V]
  {n a e T : ℝ} (F : X → Finset V) (D : Finset X)

/--
The bad given by `n ^ e * (U ∩ F x).card * (U ∩ F y).card < (((U ∩ F x) ∩ (U ∩ F y)).card :
ℝ) * U.card`.
-/
def bad (n e : ℝ) (U : Finset V) (x y : X) : Prop :=
  n ^ e * (U ∩ F x).card * (U ∩ F y).card <
    (((U ∩ F x) ∩ (U ∩ F y)).card : ℝ) * U.card

/-- The filtered set `by classical exact A.filter (bad F n e U x)` used by `Regular`. -/
def partners (n e : ℝ) (U : Finset V) (A : Finset X) (x : X) : Finset X := by
  classical
  exact A.filter (bad F n e U x)

/-- The stage data used by `Regular`, carrying `sub`, `full`, `mass`, `density`. -/
structure Stage (n a e T : ℝ) (j : ℕ) (U : Finset V) (A : Finset X) : Prop where
  sub : A ⊆ D
  full : n ^ (1-a * j) ≤ (U.card : ℝ)
  mass : n ^ (-a * T * j) * D.card ≤ (A.card : ℝ)
  density : ∀ x ∈ A, n ^ (-a + e * j) * U.card ≤ ((U ∩ F x).card : ℝ)

/-- The result data used by `Regular`, carrying `sub`, `full`, `mass`, `density`, `typical`. -/
structure Result (n a e T : ℝ) (U : Finset V) (A : Finset X) : Prop where
  sub : A ⊆ D
  full : n ^ (1-a * (a / e)) ≤ (U.card : ℝ)
  mass : n ^ (-a * T * (a / e)) * D.card ≤ (A.card : ℝ)
  density : ∀ x ∈ A, n ^ (-a) * U.card ≤ ((U ∩ F x).card : ℝ)
  typical : (∑ x ∈ A, ((partners F n e U A x).card : ℝ)) ≤
    A.card * (n ^ (-a * T) * A.card)

variable {F D} {j : ℕ} {U : Finset V} {A : Finset X}

omit [Fintype V] in
lemma Stage.lower (h : Stage F D n a e T j U A) (hn : 1 < n) (he : 0 < e) (x : X) (hx : x ∈ A) :
    n ^ (-a) * U.card ≤ ((U ∩ F x).card : ℝ) :=
  (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn.le
    (le_add_of_nonneg_right (mul_nonneg he.le (Nat.cast_nonneg _))))
    (Nat.cast_nonneg _)).trans (h.density x hx)

omit [Fintype V] in
lemma Stage.pos (h : Stage F D n a e T j U A) (hn : 1 < n) (hd : D.Nonempty) :
    A.Nonempty := by
  refine card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp ?_)
  have hD : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hd)
  exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by linarith only [hn]) _) hD) h.mass

omit [Fintype V] in
lemma Stage.length (h : Stage F D n a e T j U A) (hn : 1 < n) (he : 0 < e) (hd : D.Nonempty) :
    (j : ℝ) ≤ a / e := by
  obtain ⟨x, hx⟩ := h.pos hn hd
  have hU : 0 < (U.card : ℝ) := (Real.rpow_pos_of_pos (by linarith only [hn]) _).trans_le h.full
  have hh : n ^ (-a + e * j) ≤ 1 := (mul_le_mul_iff_left₀ hU).mp
    ((h.density x hx).trans (by rw [one_mul]; exact Nat.cast_le.mpr (card_le_card
      inter_subset_left)))
  rw [le_div_iff₀ he]
  by_contra! hneg
  exact (Real.one_lt_rpow hn (by linarith only [hneg] : 0 < -a + e * j)).not_ge hh

omit [Fintype V] in
lemma Stage.next (h : Stage F D n a e T j U A) (hn : 1 < n) (he : 0 < e) (x : X) (hx : x ∈ A)
    (hm : n ^ (-a * T) * A.card ≤ ((partners F n e U A x).card : ℝ)) :
    Stage F D n a e T (j + 1) (U ∩ F x) (partners F n e U A x) := by
  classical
  have hn' : 0 < n := by linarith only [hn]
  have hU : 0 < (U.card : ℝ) := (Real.rpow_pos_of_pos hn' _).trans_le h.full
  have hm' (y : X) (hy : y ∈ partners F n e U A x) : y ∈ A ∧ bad F n e U x y :=
    mem_filter.mp hy
  refine ⟨fun y hy => h.sub (hm' y hy).1,?_,?_,?_⟩
  · rw [Nat.cast_succ, show 1-a * ((j : ℝ) + 1) = -a + (1-a * j) by ring, Real.rpow_add hn']
    exact (mul_le_mul_of_nonneg_left h.full (by positivity)).trans (h.lower hn he x hx)
  · rw [Nat.cast_succ, show -a * T * ((j : ℝ) + 1) = -a * T + (-a * T * j) by ring,
    Real.rpow_add hn', mul_assoc]
    exact (mul_le_mul_of_nonneg_left h.mass (by positivity)).trans hm
  · intro y hy
    obtain ⟨hy', hbad⟩ := hm' y hy
    unfold bad at hbad
    rw [show (U ∩ F x) ∩ F y = (U ∩ F x) ∩ (U ∩ F y) by ext; simp; tauto,
      Nat.cast_succ, show -a + e * ((j : ℝ) + 1) = e + (-a + e * j) by ring, Real.rpow_add hn']
    apply (mul_le_mul_iff_left₀ hU).mp
    refine le_trans ?_ hbad.le
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (h.density y hy')
      (show 0 ≤ n ^ e * ((U ∩ F x).card : ℝ) by positivity))

end Regular
end
end PolyDiam.ManyStep

end

-- PolyManySelect
section

/-! # Stopping the regularisation and recording the size of the survivors -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Regular
variable {V X : Type} [Fintype V] [DecidableEq V] {n a e T : ℝ}
  (F : X → Finset V) (D : Finset X)

theorem select (hn : 1 < n) (hn' : (Fintype.card V : ℝ) = n)
    (ha : 0 ≤ a) (he : 0 < e) (ht : 0 ≤ T) (hd : D.Nonempty)
    (hF : ∀ x ∈ D, n ^ (1 - a) ≤ ((F x).card : ℝ)) :
    ∃ U A, Result F D n a e T U A := by
  classical
  have hn₀ : 0 < n := by linarith only [hn]
  by_contra hneg
  have all (j : ℕ) : ∃ U A, Stage F D n a e T j U A := by
    induction j with
    | zero =>
      refine ⟨univ, D, Subset.rfl,?_,?_, fun x hx => ?_⟩
      · simp [hn']
      · simp [Real.rpow_zero]
      · rw [Nat.cast_zero, mul_zero, add_zero, card_univ, hn', univ_inter]
        exact le_trans (le_of_eq (by rw [show 1-a = -a + 1 by ring, Real.rpow_add hn₀,
          Real.rpow_one]))
          (hF x hx)
    | succ j ih =>
      obtain ⟨U, A, h⟩ := ih
      by_cases hstep : ∃ x ∈ A, n ^ (-a * T) * A.card ≤ ((partners F n e U A x).card : ℝ)
      · obtain ⟨x, hx, hx'⟩ := hstep
        exact ⟨_, _, h.next hn he x hx hx'⟩
      push Not at hstep
      have hj := h.length hn he hd
      exfalso
      refine hneg ⟨U, A, h.sub,?_,?_, fun x hx => h.lower hn he x hx,?_⟩
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hn.le
          (sub_le_sub_left (mul_le_mul_of_nonneg_left hj ha) 1)) h.full
      · exact le_trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hn.le
            (mul_le_mul_of_nonpos_left hj (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht)))
          (Nat.cast_nonneg _)) h.mass
      · exact (sum_le_sum (s := A) fun x hx => (hstep x hx).le).trans_eq
          (by rw [sum_const, nsmul_eq_mul])
  obtain ⟨j, hj⟩ := exists_nat_gt (a / e)
  obtain ⟨_, _, hh⟩ := all j
  exact hj.not_ge (hh.length hn he hd)

end Regular
end
end PolyDiam.ManyStep

end

-- PolyManyCoefficient
section

/-! # Two deterministic bounds on the density coefficient in A9 -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V : Type} [Fintype V] {i : ℕ}

lemma desc_lo (m : ℕ) (hm : 0 < (m : ℝ)) (hi : 4 * (i : ℝ) ^ 2 ≤ m) :
    3 / 4 * (m : ℝ) ^ i ≤ m.descFactorial i := by
  have h := falling.near hm hi
  rw [falling, le_div_iff₀ (by positivity)] at h
  exact h

lemma desc_hi (m i : ℕ) : (m.descFactorial i : ℝ) ≤ (m : ℝ) ^ i :=
  by exact_mod_cast Nat.descFactorial_le_pow m i

lemma rho_lo (F : Finset V) (hf : 0 < (F.card : ℝ)) (hi : i ≤ F.card)
    (hsize : 4 * (i : ℝ) ^ 2 ≤ F.card) :
    3 / 4 * ((F.card : ℝ) / Fintype.card V) ^ i ≤ rho i F := by
  have hn : 0 < ((Fintype.card V).descFactorial i : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hi.trans (card_le_univ _)))
  rw [div_pow,← mul_div_assoc, rho]
  exact div_le_div₀ (Nat.cast_nonneg _) (desc_lo _ hf hsize) hn (desc_hi _ _)

lemma coeff_bound (U F G H : Finset V) {x : ℝ}
    (hf : 0 < (F.card : ℝ)) (hg : 0 < (G.card : ℝ)) (hi : i ≤ F.card) (hi' : i ≤ G.card)
    (hF : 4 * (i : ℝ) ^ 2 ≤ F.card) (hG : 4 * (i : ℝ) ^ 2 ≤ G.card)
    (hx : (H.card : ℝ) * U.card ≤ x * F.card * G.card) :
    rho i U / (rho i F * rho i G) * rho i H ≤ 2 * x ^ i := by
  have hn : 0 < ((Fintype.card V).descFactorial i : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hi.trans (card_le_univ _)))
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (rho_pos _ hi) (rho_pos _ hi'))]
  simp only [rho, div_mul_div_comm]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hxp : 0 ≤ x := by
    have h := (show 0 ≤ (H.card : ℝ) * U.card by positivity).trans hx
    exact (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h hg) hf)
  calc
    _ ≤ (U.card : ℝ) ^ i * (H.card : ℝ) ^ i :=
      mul_le_mul (desc_hi _ _) (desc_hi _ _) (by positivity) (by positivity)
    _ = ((H.card : ℝ) * U.card) ^ i := by rw [mul_pow, mul_comm]
    _ ≤ (x * F.card * G.card) ^ i := pow_le_pow_left₀ (by positivity) hx _
    _ ≤ 2 * x ^ i * ((3 / 4 * (F.card : ℝ) ^ i) * (3 / 4 * (G.card : ℝ) ^ i)) := by
      rw [mul_pow, mul_pow]
      linarith only [show 0 ≤ x ^ i * (F.card : ℝ) ^ i * (G.card : ℝ) ^ i by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (desc_lo _ hf hF) (desc_lo _ hg hG) (by positivity) (by positivity))
      (by positivity)

end
end PolyDiam.ManyStep

end

-- PolyManyBundle
section

/-! # The packet associated with a regularised family of fixed sets -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section


variable {V : Type} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The regions given by `BoundaryDecay.fixed c`. -/
abbrev regions (c : Perm V) : Finset V := BoundaryDecay.fixed c

open scoped Classical in
/-- The clash given by `q < (fixed (y⁻¹ * x) : ℝ)`. -/
def clash (q : ℝ) (x y : Perm V) : Prop := q < (fixed (y⁻¹ * x) : ℝ)
open scoped Classical in
/-- The filtered set `D.filter (clash q x)` used by `ManyStep`. -/
def closePairs (D : Finset (Perm V)) (q : ℝ) (x : Perm V) := D.filter (clash q x)

open scoped Classical in
/-- The uniform condition `∀ x ∈ D, ((closePairs D q x).card : ℝ) ≤ τ * D.card`. -/
def Thin (D : Finset (Perm V)) (q τ : ℝ) :=
  ∀ x ∈ D, ((closePairs D q x).card : ℝ) ≤ τ * D.card

open scoped Classical in
/-- The bundle data in the many step construction. -/
def bundle (A : Finset (Perm V)) [Nonempty (↥A)] (U : Finset V) : Family V (↥A) where
  p := Mean.uniform
  c x := x.val
  U := U
  F x := U ∩ regions x.val
  sub _ := inter_subset_left
  fixes _ _ hz := (mem_filter.mp (mem_inter.mp hz).2).2

namespace Regular
variable {A D : Finset (Perm V)} {U : Finset V} {n a e T q : ℝ} {i : ℕ}

open scoped Classical in
lemma Result.pos (h : Result regions D n a e T U A) (hn : 1 < n) (hd : D.Nonempty) :
    A.Nonempty := by
  have hD : 0 < (D.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hd)
  exact card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by linarith only [hn]) _) hD) h.mass))

open scoped Classical in
lemma Result.thin (h : Result regions D n a e T U A) (hn : 1 < n)
    {p : ℝ} (ht : 0 ≤ T) (hp : a + a * (a / e) ≤ p) (hD : Thin D q (n ^ (-p * T))) :
    Thin A q (n ^ (-a * T)) := by
  intro x hx
  calc
    _ ≤ ((closePairs D q x).card : ℝ) := Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ h.sub))
    _ ≤ n ^ (-p * T) * D.card := hD x (h.sub hx)
    _ ≤ n ^ (-a * T + (-a * T * (a / e))) * D.card := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hn.le
        (by linarith only [mul_le_mul_of_nonneg_right hp ht])
    _ ≤ _ := by
      have hn' : 0 < n := by linarith only [hn]
      rw [Real.rpow_add hn', mul_assoc]
      exact mul_le_mul_of_nonneg_left h.mass (by positivity)

open scoped Classical in
/-- The wide data used by `Regular`, carrying `pos`, `rich`, `width`. -/
structure Wide (U : Finset V) (A : Finset (Perm V)) (i : ℕ) : Prop where
  pos : ∀ x ∈ A, 0 < ((U ∩ regions x).card : ℝ)
  rich : ∀ x ∈ A, i ≤ (U ∩ regions x).card
  width : ∀ x ∈ A, 4 * (i : ℝ) ^ 2 ≤ (U ∩ regions x).card

variable [Nonempty (↥A)]

open scoped Classical in
lemma Wide.bound (h : Wide U A i) (x y : ↥A) {c : ℝ}
    (hc : (((U ∩ regions x.val) ∩ (U ∩ regions y.val)).card : ℝ) * U.card ≤
      c * (U ∩ regions x.val).card * (U ∩ regions y.val).card) :
    (bundle A U).coeff i x y ≤ 2 * c ^ i :=
  coeff_bound _ _ _ _ (h.pos _ x.property) (h.pos _ y.property)
    (h.rich _ x.property) (h.rich _ y.property) (h.width _ x.property)
      (h.width _ y.property) hc

open scoped Classical in
lemma Wide.rough (h : Wide U A i) (hn : 1 < n)
    (hr : Result regions D n a e T U A) (x y : ↥A) :
    (bundle A U).coeff i x y ≤ 2 * n ^ (a * (i : ℝ)) := by
  have hn' : 0 < n := by linarith only [hn]
  rw [Real.rpow_mul_natCast hn'.le]
  apply h.bound
  have hu : (U.card : ℝ) ≤ n ^ a * (U ∩ regions x.val).card := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hr.density _ x.property) (by positivity))
    rw [← mul_assoc,← Real.rpow_add hn', add_neg_cancel, Real.rpow_zero, one_mul]
  rw [mul_comm _ (U.card : ℝ)]
  exact mul_le_mul hu (Nat.cast_le.mpr (card_le_card inter_subset_right))
    (Nat.cast_nonneg _) (by positivity)

open scoped Classical in
lemma Wide.fail_le (h : Wide U A i) (hn : 1 < n) (q e : ℝ) (x y : ↥A) :
    (bundle A U).fail i q (2 * n ^ (e * (i : ℝ))) x y ≤
      (if bad regions n e U x.val y.val then 1 else 0) +
      (if clash q x.val y.val then 1 else 0) := by
  by_cases hb : bad regions n e U x.val y.val
  · refine (Family.fail_range _ _ _ _ _).2.trans ?_
    simp only [hb,↓reduceIte]
    split <;> norm_num
  by_cases hc : clash q x.val y.val
  · exact (Family.fail_range _ _ _ _ _).2.trans_eq (by simp [hb, hc])
  have h₁ : (bundle A U).agreement x y ≤ q := le_of_not_gt hc
  have h₂ : (bundle A U).coeff i x y ≤ 2 * n ^ (e * (i : ℝ)) := by
    rw [Real.rpow_mul_natCast (by linarith only [hn] : 0 ≤ n)]
    exact h.bound _ _ (le_of_not_gt hb)
  simp [Family.fail, h₁, h₂, hb, hc]

open scoped Classical in
theorem exceptional (h : Wide U A i) (hn : 1 < n) (hr : Result regions D n a e T U A)
    (hc : Thin A q (n ^ (-a * T))) :
    (bundle A U).p.E (fun x => (bundle A U).p.E
      ((bundle A U).fail i q (2 * n ^ (e * (i : ℝ))) x)) ≤ 2 * n ^ (-a * T) := by
  have h' : 0 < (A.card : ℝ) := by rw [← Fintype.card_coe]; positivity
  let f (x : Perm V) := ((partners regions n e U A x).card : ℝ)
  let g (x : Perm V) := ((closePairs A q x).card : ℝ)
  refine le_trans (b := Mean.uniform.E fun x : ↥A =>
    (f x.val + g x.val) / A.card) (Mean.mono _ fun x => ?_) ?_
  · change Mean.uniform.E _ ≤ _
    rw [Mean.all, Fintype.card_coe]
    refine div_le_div_of_nonneg_right ((sum_le_sum fun y _ => h.fail_le hn q e x y).trans_eq ?_)
      h'.le
    rw [sum_add_distrib]
    simp only [f, g, partners, closePairs]
    rw [univ_eq_attach, sum_attach A (fun y =>
      if bad regions n e U x.val y then (1 : ℝ) else 0),
      sum_attach A (fun y => if clash q x.val y then (1 : ℝ) else 0)]
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [Mean.all, Fintype.card_coe,← sum_div, univ_eq_attach,
    sum_attach A (fun x => f x + g x), sum_add_distrib,
    div_le_iff₀ h', div_le_iff₀ h']
  have h₁ : (∑ x ∈ A, g x) ≤ A.card * (n ^ (-a * T) * A.card) :=
    (sum_le_sum (s := A) fun x hx => hc x hx).trans_eq (by rw [sum_const, nsmul_eq_mul])
  exact (add_le_add hr.typical h₁).trans_eq (by ring)

end Regular
end
end PolyDiam.ManyStep

end

-- PolyManyScale
section

/-! # Parameters of the large jump -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

/-- The alpha given by `(r ^ 8)⁻¹`. -/
def alpha (r : ℝ) := (r ^ 8)⁻¹
/-- The beta given by `(r ^ 12)⁻¹`. -/
def beta (r : ℝ) := (r ^ 12)⁻¹
/-- The charge given by `(r ^ 2)⁻¹`. -/
def charge (r : ℝ) := (r ^ 2)⁻¹
/-- The extra given by `1 / (10 ^ 7 * r ^ 13)`. -/
def extra (r : ℝ) := 1 / (10 ^ 7 * r ^ 13)
/-- The depth given by `1 / (1000 * r)`. -/
def depth (r : ℝ) := 1 / (1000 * r)
/-- The toll given by `n ^ (-(1 / 10 ^ 8 : ℝ) * beta r * k)`. -/
def toll (n r k : ℝ) := n ^ (-(1 / 10 ^ 8 : ℝ) * beta r * k)

/-- The scale data used by `ManyStep`, carrying `base`, `root`, `level`, `low`, `top`. -/
structure Scale (n k r T : ℝ) : Prop where
  base : 12 ≤ n
  root : 100 ≤ n ^ ((1 : ℝ) / 10)
  level : 1000 ≤ k
  low : k ≤ n ^ ((1 : ℝ) / 10000)
  top : T ≤ n ^ ((1 : ℝ) / 10000)
  big : 10 ^ 20 ≤ r
  gap : k / 8 ≤ alpha r * T
  saving : 1 / 2 ≤ beta r * log n
  deep : 10 ^ 8 ≤ beta r * k

namespace Scale
variable {n k r T : ℝ}

lemma arithmetic (hr : (10 : ℝ) ^ 20 ≤ r) :
    alpha r + alpha r * (alpha r / extra r) ≤ charge r ∧
    alpha r + alpha r * (alpha r / extra r) ≤ depth r ∧
    depth r ≤ 1 / 10 ∧
    800 * alpha r * r ≤ 1 ∧ beta r ≤ 1 := by
  have hr₁ : 1 ≤ r := by linarith only [hr]
  have hr₀ : 0 < r := by linarith only [hr]
  have h : alpha r + alpha r * (alpha r / extra r) = (1 + 10 ^ 7 * r ^ 5) / r ^ 8 := by
    unfold alpha extra
    field_simp
  rw [h]
  have h₁ : 1 + 10 ^ 7 * r ^ 5 ≤ r ^ 6 := by
    have h₂ := mul_le_mul_of_nonneg_right hr (pow_nonneg hr₀.le 5)
    linarith only [h₂, one_le_pow₀ hr₁ (n := 5)]
  have h₂ : (1 + 10 ^ 7 * r ^ 5) / r ^ 8 ≤ charge r := by
    rw [charge, div_le_iff₀ (by positivity)]
    exact h₁.trans_eq (by field_simp)
  refine ⟨h₂, h₂.trans ?_,?_,?_,?_⟩
  · unfold charge depth
    field_simp
    linarith only [hr]
  · unfold depth
    field_simp
    linarith only [hr]
  · unfold alpha
    field_simp
    linarith only [pow_le_pow_right₀ hr₁ (by decide : 1 ≤ 7), hr]
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hr₁)

variable (h : Scale n k r T)
include h

lemma large : 1 < n := lt_of_lt_of_le (by norm_num) h.base
lemma pos : 0 < n := zero_lt_one.trans h.large
lemma rk : 0 < r := lt_of_lt_of_le (by norm_num) h.big
lemma kk : 0 < k := lt_of_lt_of_le (by norm_num) h.level
lemma alpha_pos : 0 < alpha r := inv_pos.mpr (pow_pos h.rk _)
lemma beta_pos : 0 < beta r := inv_pos.mpr (pow_pos h.rk _)
lemma extra_pos : 0 < extra r := by have := h.rk; unfold extra; positivity
lemma tt : 0 < T := pos_of_mul_pos_right ((div_pos h.kk (by norm_num)).trans_le h.gap)
  h.alpha_pos.le

lemma room : 100 * (r * k) ≤ T := by
  have hr := h.rk
  have h₁ := mul_le_mul_of_nonneg_left h.gap hr.le
  have h₂ := mul_le_mul_of_nonneg_right (arithmetic h.big).2.2.2.1 h.tt.le
  linarith only [h₁, h₂]

lemma price : 100 * (r * k) * alpha r ≤ T * alpha r :=
  mul_le_mul_of_nonneg_right h.room h.alpha_pos.le

lemma toll_range : 0 < toll n r k ∧ toll n r k ≤ 1 := by
  refine ⟨Real.rpow_pos_of_pos h.pos _, Real.rpow_le_one_of_one_le_of_nonpos h.large.le ?_⟩
  have := mul_pos h.beta_pos h.kk
  linarith only [this]

lemma attrition :
    alpha r + alpha r * (alpha r / extra r) ≤ charge r := (arithmetic h.big).1

lemma survivors :
    1-depth r ≤ 1-alpha r * (alpha r / extra r) - alpha r := by
  linarith only [(arithmetic h.big).2.1]

lemma minimum : 9 / 10 ≤ 1-depth r := by
  linarith only [(arithmetic h.big).2.2.1]

lemma bs : beta r ≤ 1 := (arithmetic h.big).2.2.2.2

lemma up {i : ℝ} (hi : i ≤ r * k) : i ≤ n ^ ((1 : ℝ) / 10000) := by
  have h₁ := mul_pos h.rk h.kk
  linarith only [h.room, h₁, h.top, hi]

lemma margin {i : ℝ} (hi : i ≤ r * k) : i + 1 ≤ n ^ ((1 : ℝ) / 100) := by
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h.large.le
    (by norm_num : (1 : ℝ) / 10000 + 1 / 10000 ≤ 1 / 100))
  rw [Real.rpow_add h.pos]
  have h₂ : 2 ≤ n ^ ((1 : ℝ) / 10000) := by linarith only [h.low, h.level]
  nlinarith only [h₂, h.up hi]

end Scale
end
end PolyDiam.ManyStep

end

-- PolyManyBudget
section

/-! # Error and decay budgets for a single jump -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

lemma slack {x y n c : ℝ} (hn : 1 ≤ n) (hc : c ≤ n) (h : x + 1 ≤ y) :
    c * n ^ x ≤ n ^ y := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  refine (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn'.le x)).trans ?_
  rw [mul_comm,← Real.rpow_add_one hn'.ne']
  exact Real.rpow_le_rpow_of_exponent_le hn h

namespace Scale
variable {n k r T i s : ℝ} (h : Scale n k r T)
include h

lemma ratio {S D P : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hK : S * D ≤ n ^ (T / (4 * r ^ 8))) (hP : P ≤ 2 * n ^ (-alpha r * T)) :
    S * D * P ≤ (n ^ (-alpha r * T / 4)) ^ 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left hP (mul_nonneg hS hD)) ?_
  have hn := h.pos
  refine le_trans (mul_le_mul_of_nonneg_right hK (by positivity)) ?_
  rw [mul_left_comm,← Real.rpow_add hn,← Real.rpow_mul_natCast hn.le]
  refine slack h.large.le (by linarith only [h.base]) ?_
  push_cast
  rw [show T / (4 * r ^ 8) = alpha r * T / 4 by unfold alpha; field_simp]
  linarith only [h.gap, h.level]

lemma pairing (hi : i ≤ r * k) (hs : k ≤ 200 * s) :
    2 * n ^ (extra r * i) * n ^ (-beta r / 30 * s) +
      2 * n ^ (alpha r * i) * n ^ (-alpha r * T / 4) ≤ toll n r k ^ 2 / 2 := by
  have h₀ : 8 * n ^ (extra r * i+ -beta r / 30 * s) ≤ toll n r k ^ 2 := by
    rw [toll,← Real.rpow_mul_natCast h.pos.le]
    apply slack h.large.le (by linarith only [h.base])
    have h₁ := mul_le_mul_of_nonneg_left hi h.extra_pos.le
    have he : extra r * (r * k) = beta r * k / 10 ^ 7 := by
      have hr := h.rk
      unfold extra beta
      field_simp
    rw [he] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hs h.beta_pos.le
    push_cast
    linarith only [h₁, h₂, h.deep]
  have h₁ : 8 * n ^ (alpha r * i + -alpha r * T / 4) ≤ toll n r k ^ 2 := by
    rw [toll,← Real.rpow_mul_natCast h.pos.le]
    apply slack h.large.le (by linarith only [h.base])
    have h₂ := mul_le_mul_of_nonneg_left hi h.alpha_pos.le
    have h₃ := mul_le_mul_of_nonneg_right h.bs h.kk.le
    push_cast
    linarith only [h₂, h₃, h.price, h.level, h.gap]
  rw [Real.rpow_add h.pos] at h₀ h₁
  linarith only [h₀, h₁]

lemma tilted {u : ℝ} (hu : n ^ (-k / 200) ≤ u) :
    (n ^ (-k / 5)) ^ 2 ≤ u ^ 2 * (toll n r k ^ 6 / 8) := by
  have hn := h.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hu 2)
    (show 0 ≤ toll n r k ^ 6 / 8 by positivity))
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num), mul_comm, toll,
    ← Real.rpow_mul_natCast hn.le,← Real.rpow_mul_natCast hn.le,
    ← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
  apply slack h.large.le (by linarith only [h.base])
  push_cast
  linarith only [h.level, mul_le_mul_of_nonneg_right h.bs h.kk.le]

lemma smooth_cost {s : ℕ} (hs : (s : ℝ) ≤ k / 100) :
    ((n : ℝ) ^ s * n ^ (k / 100) * n ^ (-k / 5)) ^ 2 ≤ toll n r k ^ 6 / 8 := by
  have hn := h.pos
  rw [le_div_iff₀ (by norm_num), mul_comm, toll,← Real.rpow_natCast n s,← Real.rpow_add hn,
    ← Real.rpow_add hn,← Real.rpow_mul_natCast hn.le,← Real.rpow_mul_natCast hn.le]
  apply slack h.large.le (by linarith only [h.base])
  push_cast
  linarith only [h.level, mul_le_mul_of_nonneg_right h.bs h.kk.le, hs]

lemma coefficient {x y u : ℝ} (hx : n ^ (-k / 200) ≤ x) (hy : n ^ (-k / 200) ≤ y) (hu : u ≤ 1) :
    u / (x * y) ≤ n ^ (k / 100) := by
  have hn := h.pos
  have hh : 0 < n ^ (-k / 200) := by positivity
  rw [div_le_iff₀ (mul_pos (hh.trans_le hx) (hh.trans_le hy))]
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul hx hy hh.le (hh.trans_le hx).le) (by positivity)))
  rw [← Real.rpow_add hn,← Real.rpow_add hn,
    show k / 100 + (-k / 200 + -k / 200) = 0 by ring, Real.rpow_zero]

end Scale
end
end PolyDiam.ManyStep

end

-- PolyManySizes
section

/-! # Lower bounds for prefix densities on the regularised sets -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

lemma wide_number {n m i : ℝ} (hn : 1 ≤ n)
    (hbig : 4 ≤ n ^ ((1 : ℝ) / 10000)) (hi : i ≤ n ^ ((1 : ℝ) / 10000))
    (hi' : 0 ≤ i) (hm : n ^ ((9 : ℝ) / 10) ≤ m) :
    0 < m ∧ i ≤ m ∧ 4 * i ^ 2 ≤ m := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  refine ⟨(Real.rpow_pos_of_pos hn' _).trans_le hm,
    hi.trans ((Real.rpow_le_rpow_of_exponent_le hn (by norm_num)).trans hm),?_⟩
  refine le_trans (mul_le_mul hbig (pow_le_pow_left₀ hi' hi 2)
    (sq_nonneg _) (by positivity)) ?_
  rw [← Real.rpow_mul_natCast hn'.le,← Real.rpow_add hn']
  exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)).trans hm

namespace Scale
variable {n k r T : ℝ} (h : Scale n k r T)
include h

lemma density {d : ℝ} (hd : n ^ (1 - alpha r * (alpha r / extra r)) ≤ d) :
    n ^ (1-depth r) ≤ d ∧ n ^ (1-depth r) ≤ n ^ (-alpha r) * d := by
  constructor
  · exact (Real.rpow_le_rpow_of_exponent_le h.large.le
      (by linarith only [h.survivors, h.alpha_pos])).trans hd
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg h.pos.le _))
    rw [← Real.rpow_add h.pos]
    exact Real.rpow_le_rpow_of_exponent_le h.large.le (by linarith only [h.survivors])

lemma width {i m : ℕ} (hi : (i : ℝ) ≤ r * k) (hm : n ^ (1 - depth r) ≤ (m : ℝ)) :
    0 < (m : ℝ) ∧ i ≤ m ∧ 4 * (i : ℝ) ^ 2 ≤ m := by
  obtain ⟨h₁, h₂, h₃⟩ := wide_number h.large.le (by linarith only [h.low, h.level]) (h.up hi)
    (Nat.cast_nonneg _) ((Real.rpow_le_rpow_of_exponent_le h.large.le h.minimum).trans hm)
  exact ⟨h₁, Nat.cast_le.mp h₂, h₃⟩

variable {V : Type} [Fintype V]

lemma density_bound (hn : (Fintype.card V : ℝ) = n) {i : ℕ} (hi : (i : ℝ) ≤ r * k)
    {F : Finset V} (hf : n ^ (1 - depth r) ≤ (F.card : ℝ)) :
    n ^ (-k / 200) ≤ rho i F := by
  obtain ⟨hp, h₁, h₂⟩ := h.width hi hf
  refine le_trans ?_ (rho_lo F hp h₁ h₂)
  rw [hn]
  have he : n ^ (-depth r) ≤ (F.card : ℝ) / n := by
    rw [le_div_iff₀ h.pos,← Real.rpow_add_one h.pos.ne', neg_add_eq_sub]
    exact hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg h.pos.le _) he i) (by norm_num : (0 : ℝ) ≤ 3 / 4))
  rw [← Real.rpow_mul_natCast h.pos.le]
  have h₃ : 2 * n ^ (-k / 200) ≤ n ^ (-depth r * (i : ℝ)) := by
    apply slack h.large.le (by linarith only [h.base])
    have hr := h.rk
    have h₀ := mul_le_mul_of_nonneg_left hi (by unfold depth; positivity : 0 ≤ depth r)
    rw [show depth r * (r * k) = k / 1000 by unfold depth; field_simp] at h₀
    linarith only [h₀, h.level]
  linarith only [h₃, Real.rpow_nonneg h.pos.le (-k / 200)]

variable [DecidableEq V] {D A : Finset (Perm V)} {U : Finset V}

lemma counts (hn : (Fintype.card V : ℝ) = n) {i : ℕ} (hi : (i : ℝ) ≤ r * k)
    (hr : Regular.Result regions D n (alpha r) (extra r) T U A) :
    Regular.Wide U A i ∧ i ≤ U.card ∧ n ^ (-k / 200) ≤ rho i U ∧
      ∀ x ∈ A, n ^ (-k / 200) ≤ rho i (U ∩ regions x) := by
  obtain ⟨hu, hf⟩ := h.density hr.full
  have h₁ (x) (hx : x ∈ A) := h.width hi (hf.trans (hr.density x hx))
  exact ⟨⟨fun x hx => (h₁ x hx).1, fun x hx => (h₁ x hx).2.1, fun x hx => (h₁ x hx).2.2⟩,
    (h.width hi hu).2.1, h.density_bound hn hi hu,
    fun x hx => h.density_bound hn hi (hf.trans (hr.density x hx))⟩

end Scale
end
end PolyDiam.ManyStep

end

-- PolyManyRows
section

/-! # The weighted jump for any locally flat middle law -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Scale

variable {V : Type} [Fintype V] [DecidableEq V] {σ d : Prob V} {i k : ℕ}
  {r T : ℝ} (h : Scale (Fintype.card V) k r T)
include h

omit [DecidableEq V] in
lemma exponents {j : ℕ} (hj : (j : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 10000)) :
    j ≤ Fintype.card V ∧ 4 * (j : ℝ) ^ 2 ≤ Fintype.card V ∧
      (j : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 100) ∧
      (j : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 5) := by
  have h₀ : (Fintype.card V : ℝ) ^ ((9 : ℝ) / 10) ≤ (Fintype.card V : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le h.large.le
      (by norm_num : (9 : ℝ) / 10 ≤ 1)).trans_eq (Real.rpow_one _)
  obtain ⟨_, h₁, h₂⟩ := wide_number h.large.le (by linarith only [h.low, h.level]) hj
    (Nat.cast_nonneg _) h₀
  exact ⟨Nat.cast_le.mp h₁, h₂, hj.trans (Real.rpow_le_rpow_of_exponent_le
    h.large.le (by norm_num)), hj.trans (Real.rpow_le_rpow_of_exponent_le h.large.le
    (by norm_num))⟩

lemma probes (hp : Precise σ k) (hi : (i : ℝ) ≤ r * k) :
    let n := (Fintype.card V : ℝ)
    Flat σ i (n ^ (-(k : ℝ) / 5)) ∧ Smooth σ i (k / 100) (n ^ (-(k : ℝ) / 5)) ∧
    Sharp V i (k / 100) (n ^ (1-beta r)) (n ^ (-beta r / 30 * ((k / 100 : ℕ) : ℝ))) := by
  obtain ⟨hi₁, hi₂, _, hi₃⟩ := h.exponents (h.up hi)
  obtain ⟨hk₁, _, hk₂, hk₃⟩ := h.exponents h.low
  have hk₀ : 1000 ≤ k := Nat.cast_le (α := ℝ) |>.mp (by exact_mod_cast h.level)
  have hr := compare hp h.base (by omega) hk₁ hk₂ hi₁ hi₂ (h.margin hi)
  exact ⟨hr.1, hr.2, Variable.sharp_rate h.large.le h.beta_pos h.bs h.saving h.root hi₃
    ((Nat.cast_le.mpr (Nat.div_le_self k 100)).trans hk₃)⟩

lemma rows {D A : Finset (Perm V)} [Nonempty (↥A)] {U : Finset V}
    (hp : Precise σ k) (hi : (i : ℝ) ≤ r * k)
    (hr : Regular.Result regions D (Fintype.card V) (alpha r) (extra r) T U A)
    (hD : Thin D ((Fintype.card V : ℝ) ^ (1 - beta r)) ((Fintype.card V : ℝ) ^ (-charge r * T)))
    {M : ℝ} (hM : 0 ≤ M) (hd : ∀ z, d.w z ≤ M) (B : Finset (Perm V))
    (hz : ∀ g z x, x ∈ D → σ.w g ≠ 0 → d.w (z * (x * g⁻¹)) ≠ 0 → z ∈ B)
    (hB : (B.card : ℝ) * M ≤ (Fintype.card V : ℝ) ^ (T / (4 * r ^ 8))) {δ : ℝ}
    (hδ : PrefixBound i (triple σ d) δ) :
    RowBound i (k / 100) (triple σ d) (2 * δ + 7 * toll (Fintype.card V) r k) := by
  obtain ⟨hw, hu, hru, hrf⟩ := h.counts rfl hi hr
  obtain ⟨hl, hsm, hsharp⟩ := h.probes hp hi
  have hf := Regular.exceptional hw h.large hr (hr.thin h.large h.tt.le h.attrition hD)
  have hprob := h.ratio (Nat.cast_nonneg B.card) hM hB hf
  have hn := h.pos
  have hk : 1000 ≤ k := by exact_mod_cast h.level
  have h₁ : (k : ℝ) ≤ 200 * ((k / 100 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k ≤ 200 * (k / 100))
  have h₂ : ((k / 100 : ℕ) : ℝ) ≤ (k : ℝ) / 100 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : k / 100 * 100 ≤ k)
  have h₃ : -beta r / 30 * ((k / 100 : ℕ) : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [h.beta_pos]) (Nat.cast_nonneg _)
  exact (bundle A U).jump σ d (fun x => hw.rich _ x.property) hu
    hsharp (by positivity) (by positivity) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos h.large.le h₃) (hw.rough h.large hr)
    (by positivity) hd B (fun g z x => hz g z _ (hr.sub x.property))
    hprob (h.pairing hi h₁) h.toll_range.1 h.toll_range.2 hl hsm
    (fun x => h.tilted (hrf _ x.property)) (h.tilted hru)
    (fun x y => h.coefficient (hrf _ x.property) (hrf _ y.property) (rho_le _))
    (h.smooth_cost h₂) hδ

end Scale
end
end PolyDiam.ManyStep

end

-- PolyManyGain
section

/-! # A5–A10. One simultaneous family works for the entire interval of new degrees -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open WordBall

variable {V : Type} [Fintype V] [DecidableEq V] {S D : Finset (Perm V)}
  {W k : ℕ} {r : ℝ}

/-- The candidate data used by `ManyStep`, carrying `sub`, `pos`, `fixed`, `thin`. -/
structure Candidate (S : Finset (Perm V)) (W : ℕ) (D : Finset (Perm V)) (r : ℝ) : Prop where
  sub : D ⊆ ball S (10 * W)
  pos : D.Nonempty
  fixed : ∀ x ∈ D, (Fintype.card V : ℝ) ^ (1-alpha r) ≤ (PolyDiam.fixed x : ℝ)
  thin : Thin D ((Fintype.card V : ℝ) ^ (1-beta r))
    ((Fintype.card V : ℝ) ^ (-charge r * exponent S W))

lemma uniform_ball (S : Finset (Perm V)) (R : ℕ) :
    (Five.ballLaw S R).Supported S R ∧
      ∀ z, (Five.ballLaw S R).w z ≤ ((ball S R).card : ℝ)⁻¹ := by
  constructor
  · intro g hg
    by_contra h
    exact hg (by simp [Five.ballLaw, h])
  · intro z
    change (if _ then _ else _) ≤ _
    split
    · exact le_rfl
    positivity

theorem gain (hs : ∀ g ∈ S, g⁻¹ ∈ S) (he : ExactAt S W k)
    (h : Scale (Fintype.card V) k r (exponent S W))
    (hr : r ≤ 2 * (log (Fintype.card V)) ^ ((1 : ℝ) / 12)) (hc : Candidate S W D r) :
    ManyGain S W k := by
  obtain ⟨σ, hsσ, hp⟩ := he
  obtain ⟨U, A, hA⟩ := Regular.select regions D h.large rfl h.alpha_pos.le h.extra_pos
    h.tt.le hc.pos hc.fixed
  have : Nonempty (↥A) := by
    obtain ⟨x, hx⟩ := hA.pos h.large hc.pos
    exact ⟨⟨x, hx⟩⟩
  refine ⟨r, h.big, hr, fun R _ _ hB =>
    ⟨σ, Five.ballLaw S R, hp, hsσ, (uniform_ball S R).1,?_⟩⟩
  intro j _ hj δ _ hδ
  have hi : ((j-k / 100 : ℕ) : ℝ) ≤ r * k :=
    (Nat.cast_le.mpr (Nat.sub_le j _)).trans ((Nat.cast_le.mpr hj).trans (Nat.floor_le
      (mul_nonneg h.rk.le (Nat.cast_nonneg _))))
  refine h.rows hp hi hA hc.thin (by positivity) (uniform_ball S R).2 (ball S (R + 11 * W)) ?_ ?_ hδ
  · intro g z x hx hg hz
    have hg' := hsσ g hg
    have hd := (uniform_ball S R).1 _ hz
    have h₁ := mul_mem (mul_mem hd hg') (inv_mem hs (hc.sub hx))
    rw [show z * (x * g⁻¹) * g * x⁻¹ = z by group,
      show R + W + 10 * W = R + 11 * W by omega] at h₁
    exact h₁
  · have hb : 0 < ((ball S R).card : ℝ) := Nat.cast_pos.mpr
      (card_pos.mpr ⟨1, WordBall.one_mem _ _⟩)
    rw [← div_eq_mul_inv, div_le_iff₀ hb, mul_comm _ ((ball S R).card : ℝ)]
    exact hB

end
end PolyDiam.ManyStep

end

end BabaiDiameter

namespace BabaiDiameter

-- PolyMovingCentre.lean
section

-- PolyManyCentres
section

/-! # Inputs for the changing-centre argument -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Diameter WordBall Sixteen Hexagon Hexagon.Induct

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The existence condition on sources used in the many step argument. -/
def Sources (S : Finset (Perm V)) (W : ℕ) :=
  ∃ B : Finset (Perm V), B ⊆ ball S (5 * W) ∧
    (Fintype.card V : ℝ) ^ (exponent S W / 200000) ≤ (B.card : ℝ) ∧
    ∀ x ∈ B, (Fintype.card V : ℝ) ^ (1-tau) ≤ (fixed x : ℝ)

/-- The uniform condition on abundance used in the many step argument. -/
def Abundance (n₀ : ℕ) :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U W k : ℕ),
    n₀ ≤ Fintype.card V → Start S U → U ≤ W → Many S W →
    mark (Fintype.card V) ≤ k → (k : ℝ) ≤ PolyDiam.gate (Fintype.card V) →
    exponent S W ≤ PolyDiam.gate (Fintype.card V) → ExactAt S W k →
    ((ball S (30 * W)).card : ℝ) ≤ ((ball S W).card : ℝ) ^ (1 + (1 : ℝ) / 10 ^ 26) →
    ¬Small S (30 * W) → Sources S W

/-- The uniform condition on limit used in the many step argument. -/
def Limit (S : Finset (Perm V)) (W k : ℕ) :=
  ∀ (D : Finset (Perm V)) (a : ℝ), 0 < a → a ≤ tau →
    D ⊆ ball S (10 * W) →
    (Fintype.card V : ℝ) ^ (exponent S W / 250000) ≤ (D.card : ℝ) →
    (∀ x ∈ D, (Fintype.card V : ℝ) ^ (1-a) ≤ (fixed x : ℝ)) →
    (k : ℝ) / 8 ≤ a * exponent S W

end
end PolyDiam.ManyStep

end

-- PolyManyProgress
section

/-! # Changing the agreement threshold

Increase r by one percent at each failed test. A nontrivial pair must
exist at any failed test, forcing the next saving to exceed 1/(2 log n).
-/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

/-- The next r given by `101 / 100 * r`. -/
def nextR (r : ℝ) := 101 / 100 * r
/-- The reserve given by `1 / 250000 + 100 * charge r`. -/
def reserve (r : ℝ) := 1 / 250000 + 100 * charge r

lemma reprice {r : ℝ} (hr : 10 ^ 20 ≤ r) :
    r + 1 ≤ nextR r ∧ beta r ≤ alpha (nextR r) ∧
    5 / 6 * beta r ≤ beta (nextR r) ∧
    reserve (nextR r) ≤ reserve r - charge r := by
  have hr₀ : 0 < r := by linarith only [hr]
  have hr₁ : 1 ≤ r := by linarith only [hr]
  refine ⟨by unfold nextR; linarith only [hr],?_,?_,?_⟩
  · unfold nextR alpha beta
    field_simp
    linarith only [hr, pow_le_pow_right₀ hr₁ (by decide : 1 ≤ 4)]
  · unfold nextR beta
    field_simp
    norm_num
  · unfold reserve charge nextR
    field_simp
    ring_nf
    norm_num

lemma reserve_low (r : ℝ) :
    1 / 250000 ≤ reserve r := le_add_of_nonneg_right (by unfold charge; positivity)

lemma reserve_initial :
    reserve (10 ^ 20) ≤ 1 / 200000 ∧ alpha (10 ^ 20) = tau := by
  norm_num [reserve, alpha, charge, tau]

lemma threshold {n r : ℝ} (hn : 1 < n) (h : beta r * log n ≤ 3 / 5) :
    49 * n / 100 ≤ n ^ (1-beta r) := by
  have hn' := zero_lt_one.trans hn
  rw [Real.rpow_sub hn', Real.rpow_one, div_eq_mul_inv n,← Real.rpow_neg hn'.le,
    Real.rpow_def_of_pos hn']
  have h₁ : 7 / 10 ≤ exp (log n * -beta r / 2) := le_trans
    (by linarith only [h]) (Real.add_one_le_exp _)
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  rw [← exp_natCast_mul] at h₂
  push_cast at h₂
  rw [show 2 * (log n * -beta r / 2) = log n * -beta r by ring] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₂ hn'.le]

lemma boundR {r L : ℝ} (hr : 10 ^ 20 ≤ r) (hs : 1 / 2 ≤ beta r * L) :
    r ≤ 2 * L ^ ((1 : ℝ) / 12) := by
  have hr₀ : 0 < r := by linarith only [hr]
  rw [beta,← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hs
  have hL : 0 < L := by linarith only [hs, show 0 < r ^ 12 by positivity]
  apply le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast hL.le]
  norm_num
  linarith only [hL, hs]

lemma start_save {n : ℕ} (hL : (10 : ℝ) ^ 240 ≤ log n) :
    1 / 2 ≤ beta (10 ^ 20) * log n := by
  unfold beta
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith only [hL]

lemma growth_save {r L k : ℝ} (hs : 1 / 2 ≤ beta r * L) (hL : 10 ^ 8 ≤ L)
    (hk : L ^ 4 ≤ k) : 10 ^ 8 ≤ beta r * k := by
  have h₁ : (1 : ℝ) ≤ L := by linarith only [hL]
  have h₂ : 0 ≤ beta r := by unfold beta; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk h₂)
  have h₃ := mul_le_mul_of_nonneg_right hs (show 0 ≤ L ^ 3 by positivity)
  have h₄ : 2 * 10 ^ 8 ≤ L ^ 3 := by
    have h₅ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 8) hL 3
    linarith only [h₅]
  linarith only [h₃, h₄]

end
end PolyDiam.ManyStep

end

-- PolyManyPool
section

/-! # Recentring in a fixed word ball -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Diameter WordBall Sixteen Hexagon Hexagon.Induct


variable {V : Type} [Fintype V] [DecidableEq V] {S B : Finset (Perm V)}
  {W : ℕ} {r : ℝ} {c : Perm V}

open scoped Classical in
/-- The translate given by `B.image fun x => c⁻¹ * x`. -/
def translate (B : Finset (Perm V)) (c : Perm V) := B.image fun x => c⁻¹ * x

open scoped Classical in
lemma card_translate (B : Finset (Perm V)) (c : Perm V) :
    (translate B c).card = B.card :=
  card_image_of_injective _ (mul_right_injective _)

open scoped Classical in
lemma thin_translate {q p : ℝ} (h : Thin B q p) (c : Perm V) :
    Thin (translate B c) q p := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have he : closePairs (translate B c) q (c⁻¹ * x) = translate (closePairs B q x) c := by
    have h₁ (z : Perm V) : clash q (c⁻¹ * x) (c⁻¹ * z) ↔ clash q x z := by
      rw [clash, clash, show (c⁻¹ * z)⁻¹ * (c⁻¹ * x) = z⁻¹ * x by group]
    ext a
    simp only [closePairs, translate, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, ha⟩
      exact ⟨z, ⟨hz, (h₁ z).mp ha⟩, rfl⟩
    rintro ⟨z, ⟨hz, ha⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, (h₁ z).mpr ha⟩
  rw [he, card_translate, card_translate]
  exact h x hx

open scoped Classical in
/-- The pool data used by `ManyStep`, carrying `sub`, `center`, `size`, `fixed`, `rate`. -/
structure Pool (S B : Finset (Perm V)) (W : ℕ) (r : ℝ) (c : Perm V) : Prop where
  sub : B ⊆ ball S (5 * W)
  center : c ∈ ball S (5 * W)
  size : (Fintype.card V : ℝ) ^ (reserve r * exponent S W) ≤ (B.card : ℝ)
  fixed : ∀ x ∈ B, (Fintype.card V : ℝ) ^ (1-alpha r) ≤ (PolyDiam.fixed (c⁻¹ * x) : ℝ)
  rate : 10 ^ 20 ≤ r
  save : 1 / 2 ≤ beta r * log (Fintype.card V)

namespace Pool

variable (h : Pool S B W r c)
include h

open scoped Classical in
lemma subball (hs : ∀ g ∈ S, g⁻¹ ∈ S) : translate B c ⊆ ball S (10 * W) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  rw [show 10 * W = 2 * (5 * W) by omega]
  exact quotient_mem hs (h.sub hy) h.center

open scoped Classical in
lemma fixed' (x : Perm V) (hx : x ∈ translate B c) :
    (Fintype.card V : ℝ) ^ (1-alpha r) ≤ (PolyDiam.fixed x : ℝ) := by
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact h.fixed y hy

open scoped Classical in
lemma enough (hn : 1 < (Fintype.card V : ℝ)) (hT : 0 ≤ exponent S W) :
    (Fintype.card V : ℝ) ^ (exponent S W / 250000) ≤ ((translate B c).card : ℝ) := by
  rw [card_translate]
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hn.le
    (by linarith only [mul_le_mul_of_nonneg_right (reserve_low r) hT])) h.size

open scoped Classical in
lemma usable (hn : 1 < (Fintype.card V : ℝ)) (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hthin : Thin B ((Fintype.card V : ℝ) ^ (1 - beta r))
      ((Fintype.card V : ℝ) ^ (-charge r * exponent S W))) :
    Candidate S W (translate B c) r := by
  refine ⟨h.subball hs,?_, h.fixed', thin_translate hthin c⟩
  rw [← card_pos, card_translate]
  exact Nat.cast_pos (α := ℝ) |>.mp
    ((Real.rpow_pos_of_pos (zero_lt_one.trans hn) _).trans_le h.size)

open scoped Classical in
lemma many (hn : 1 < (Fintype.card V : ℝ)) (hT : 0 ≤ exponent S W) :
    (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-charge r * exponent S W) * B.card := by
  have hn' := zero_lt_one.trans hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.size (by positivity))
  rw [← Real.rpow_add hn',← add_mul]
  have h₀ : 0 ≤ charge r := by unfold charge; positivity
  exact Real.one_le_rpow hn.le (mul_nonneg (by unfold reserve; linarith only [h₀]) hT)

end Pool
end
end PolyDiam.ManyStep

end

-- PolyManyRecenter
section

/-! # A new centre or an admissible family -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Diameter WordBall Sixteen Hexagon Hexagon.Induct

variable {V : Type} [Fintype V] [DecidableEq V] {S B : Finset (Perm V)}
  {W : ℕ} {r : ℝ} {c : Perm V}

open scoped Classical in
lemma separated (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬Small S (30 * W))
    (hn : 1 < (Fintype.card V : ℝ)) (hr : beta r * log (Fintype.card V) ≤ 3 / 5)
    (hB : B ⊆ ball S (5 * W)) (x : Perm V) (hx : x ∈ B) :
    (closePairs B ((Fintype.card V : ℝ) ^ (1-beta r)) x).card ≤ 1 := by
  have hn' : NoSmall S (5 * W) := by
    intro g hg hg'
    by_contra! h
    refine hsmall ⟨g, ball_mono (by omega) hg, hg',?_⟩
    have he : g.supportFinset = univ.filter (fun v => g v ≠ v) := by ext; simp
    rw [he]
    exact h
  refine le_trans (card_le_card (t := {x}) ?_) (card_singleton x).le
  intro y hy
  rw [mem_singleton]
  by_contra hne
  obtain ⟨hy', hb⟩ := mem_filter.mp hy
  have hf : 100 * (PolyDiam.fixed (y⁻¹ * x) : ℝ) < 49 * Fintype.card V := by
    exact_mod_cast (show 100 * PolyDiam.fixed (y⁻¹ * x) < 49 * Fintype.card V from
      fixed_lt hs hn' ⟨x, hB hx⟩ ⟨y, hB hy'⟩
        (fun he => hne (congrArg Subtype.val he.symm)))
  change (Fintype.card V : ℝ) ^ (1-beta r) < (PolyDiam.fixed (y⁻¹ * x) : ℝ) at hb
  linarith only [threshold hn hr, hb, hf]

open scoped Classical in
lemma Pool.next (h : Pool S B W r c)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬Small S (30 * W))
    (hn : 1 < (Fintype.card V : ℝ)) (hT : 0 ≤ exponent S W)
    (hbad : ¬ Thin B ((Fintype.card V : ℝ) ^ (1-beta r))
      ((Fintype.card V : ℝ) ^ (-charge r * exponent S W))) :
    ∃ B' c', Pool S B' W (nextR r) c' := by
  unfold Thin at hbad
  push Not at hbad
  obtain ⟨x, hx, hbad⟩ := hbad
  have h' : 3 / 5 ≤ beta r * log (Fintype.card V) := by
    by_contra! hh
    have hc := separated hs hsmall hn hh.le h.sub x hx
    exact (lt_of_le_of_lt (h.many hn hT) hbad).not_ge (by exact_mod_cast hc)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := reprice h.rate
  let A := closePairs B ((Fintype.card V : ℝ) ^ (1-beta r)) x
  refine ⟨A, x, ⟨Subset.trans (filter_subset _ _) h.sub, h.sub hx,?_,?_,
    by linarith only [h.rate, h₁],?_⟩⟩
  · have hn' := zero_lt_one.trans hn
    refine le_trans ?_ hbad.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.size (by positivity))
    rw [← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn.le
      (by linarith only [mul_le_mul_of_nonneg_right h₄ hT])
  · intro y hy
    have ha : (Fintype.card V : ℝ) ^ (1-beta r) < (PolyDiam.fixed (y⁻¹ * x) : ℝ) :=
      (mem_filter.mp hy).2
    have he : PolyDiam.fixed (x⁻¹ * y) = PolyDiam.fixed (y⁻¹ * x) := by
      unfold PolyDiam.fixed
      congr 1
      ext t
      have h₅ : x⁻¹ (y t) = t ↔ y t = x t := x.symm_apply_eq
      have h₆ : y⁻¹ (x t) = t ↔ x t = y t := y.symm_apply_eq
      rw [mem_filter, mem_filter, Perm.mul_apply, Perm.mul_apply, h₅, h₆]
      exact and_congr_right fun _ => eq_comm
    rw [he]
    exact (Real.rpow_le_rpow_of_exponent_le hn.le (sub_le_sub_left h₂ 1)).trans ha.le
  · linarith only [h', mul_le_mul_of_nonneg_right h₃ (Real.log_nonneg hn.le)]

open scoped Classical in
theorem choose (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsmall : ¬Small S (30 * W))
    (hn : 1 < (Fintype.card V : ℝ)) (hT : 0 ≤ exponent S W)
    (hL : (10 : ℝ) ^ 240 ≤ log (Fintype.card V)) (hsrc : Sources S W) :
    ∃ r B c, Pool S B W r c ∧ Candidate S W (translate B c) r := by
  by_contra hneg
  have all (j : ℕ) : ∃ r B c, (j : ℝ) ≤ r ∧ Pool S B W r c := by
    induction j with
    | zero =>
      obtain ⟨B, hB, hb, hf⟩ := hsrc
      refine ⟨10 ^ 20, B, 1, by norm_num, ⟨hB, WordBall.one_mem _ _,?_,?_, le_rfl, start_save hL⟩⟩
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hn.le
          (by linarith only [mul_le_mul_of_nonneg_right reserve_initial.1 hT])) hb
      · intro x hx
        rw [reserve_initial.2, inv_one, one_mul]
        exact hf x hx
    | succ j ih =>
      obtain ⟨r, B, c, hj, h⟩ := ih
      have hbad := fun ht => hneg ⟨r, B, c, h, h.usable hn hs ht⟩
      obtain ⟨A, x, hA⟩ := h.next hs hsmall hn hT hbad
      exact ⟨_, A, x, by rw [Nat.cast_succ]; linarith only [hj, (reprice h.rate).1], hA⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * (log (Fintype.card V)) ^ ((1 : ℝ) / 12))
  obtain ⟨r, _, _, hr, h⟩ := all j
  exact hj.not_ge (hr.trans (boundR h.rate h.save))

end
end PolyDiam.ManyStep

end

-- PolyManyBridge
section

/-! # From abundance and a bound on large fixed sets to the slow step -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Diameter WordBall Sixteen Hexagon Hexagon.Induct

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {W k : ℕ}

theorem slow (h : Frame S) (hL : (10 : ℝ) ^ 240 ≤ log (Fintype.card V))
    (hk : mark (Fintype.card V) ≤ k) (hk' : (k : ℝ) ≤ PolyDiam.gate (Fintype.card V))
    (ht : exponent S W ≤ PolyDiam.gate (Fintype.card V)) (he : ExactAt S W k)
    (hsmall : ¬Small S (30 * W)) (hsrc : Sources S W) (hlim : Limit S W k) :
    ManyGain S W k := by
  have hn : (12 : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show 12 ≤ Fintype.card V by have := h.degree; omega)
  have hn' : 1 < (Fintype.card V : ℝ) := by linarith only [hn]
  have hn₀ := zero_lt_one.trans hn'
  have hb : 1 ≤ ((ball S W).card : ℝ) := by
    exact_mod_cast (show 1 ≤ (ball S W).card from card_pos.mpr ⟨1, WordBall.one_mem _ _⟩)
  have hT : 0 ≤ exponent S W := div_nonneg (Real.log_nonneg hb) (Real.log_nonneg hn'.le)
  obtain ⟨r, B, c, hp, hc⟩ := choose h.symm hsmall hn' hT hL hsrc
  have hr : 0 < r := by linarith only [hp.rate]
  have hα : alpha r ≤ tau := by
    rw [← reserve_initial.2, alpha, alpha,← one_div,← one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < ((10 : ℝ) ^ 20) ^ 8)
      (pow_le_pow_left₀ (by norm_num) hp.rate _)
  have h₁ := hlim _ _ (by unfold alpha; positivity) hα hc.sub (hp.enough hn' hT) hc.fixed
  have h₂ : log (Fintype.card V) ^ 4 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have h₃ : 1000 ≤ (k : ℝ) := by
    exact_mod_cast (show 1000 ≤ k by have := mark_large h; omega)
  have h₄ : (100 : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [Real.rpow_def_of_pos hn₀]
    exact le_trans (by linarith only [h.large]) (Real.add_one_le_exp _)
  exact gain h.symm he ⟨hn, h₄, h₃, hk', ht, hp.rate, h₁, hp.save, growth_save hp.save (by
    linarith only [h.large]) h₂⟩
    (boundR hp.rate hp.save) hc

end
end PolyDiam.ManyStep

end

-- PolyManyPlateau
section

/-! # Extending the model on a prefix to the range T ≥ 4(log n)^4 -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}

/-- The plateau data used by `Entropy`, carrying `H`, `hT`, `low`, `high`, `small`. -/
structure Plateau (S : Finset (Perm V)) (R : ℕ) (T : ℝ) : Prop where
  H : Frame S
  hT : T = exponent S R
  low : log (Fintype.card V) ^ 4 ≤ T
  high : T ≤ PolyDiam.gate (Fintype.card V)
  small : ¬ Small S (12 * R)
  hv : ((ball S (9 * R)).card : ℝ) < ((ball S R).card : ℝ) ^ (1 + growth * (1 / 10 ^ 13))
  law : Sixteen.Ready S R (mark (Fintype.card V))

namespace Plateau
variable (H : Plateau S R T)
include H

lemma hn : 1 < (Fintype.card V : ℝ) := by
  exact_mod_cast (show 1 < Fintype.card V from lt_of_lt_of_le (by decide) H.H.nine_le)

lemma ht : 10 ^ 24 ≤ T := by
  linarith only [H.low, pow_le_pow_left₀ (by norm_num) H.H.large 4]

lemma hp : 0 < T := by linarith only [H.ht]

lemma space (hi : (i : ℝ) ≤ T) :
    Fintype.card V + 12 ≤ 3 * (Fintype.card V-i) ∧ i ≤ Fintype.card V := by
  have hn : 100 ≤ Fintype.card V := le_trans (by decide) H.H.degree
  have hcap : 2 * i ≤ Fintype.card V := by
    exact_mod_cast le_trans (mul_le_mul_of_nonneg_left (hi.trans H.high)
      (by norm_num : (0 : ℝ) ≤ 2)) (room_gate H.H.nine_le H.H.large)
  omega

theorem local_model (hi : (i : ℝ) ≤ (1 - 1 / 10 ^ 8) * T) : Anchor.law S R i := by
  have h := H.H
  have hr := H.law
  have hns := H.small
  let n := Fintype.card V
  let L := log n
  let D := mark n
  let s := width n
  let m := ⌊T-1⌋₊
  have hn : 1 < n := lt_of_lt_of_le (by decide) h.nine_le
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  have hbig := long_log hl h.logs
  have hs : (s : ℝ) ≤ 11 * L :=
    (Nat.ceil_lt_add_one (show 0 ≤ 10 * L by positivity)).le.trans (by linarith only [hL])
  have h3 : L ^ 3 ≤ T := (pow_le_pow_right₀
      (by linarith only [hL] : 1 ≤ L) (by decide : 3 ≤ 4)).trans H.low
  have hlog : 6 ≤ log T := by
    have hl' := log_le_log hl (show L ≤ T by
      linarith only [h3, pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L) (by decide : 1 ≤ 3)])
    exact (by norm_num : (6 : ℝ) ≤ 100000).trans (h.logs.trans hl')
  have hi' : (i : ℝ) ≤ (1-(log T / L) / 100000000 / 4) * T := by
    have h₀ : log T / L ≤ 1 := (div_le_one hl).mpr
      (log_le_log H.hp (H.hT.le.trans (exp_upper S R h.nine_le)))
    linarith only [hi, mul_le_mul_of_nonneg_right h₀ H.hp.le, H.hp]
  obtain ⟨him, hmp, hgap⟩ := gap hbig h3 hlog (rfl : m = ⌊T-1⌋₊) hi'
  have hmt : (m : ℝ) ≤ T-1 := Nat.floor_le (by
    linarith only [h3, pow_le_pow_left₀ (by norm_num) hL 3])
  have hmn : m ≤ n := Nat.cast_le.mp
    ((hmt.trans (sub_le_self _ zero_le_one)).trans (H.hT.le.trans (exp_upper S R h.nine_le)))
  have hdn : D ≤ n := (mark_bounds h).2.2.1
  obtain ⟨hsd, hdec⟩ := decay hbig hs (show L ^ 4 ≤ (D : ℝ) from Nat.le_ceil _) hmp hgap
  obtain ⟨hcost, hcost'⟩ := costs hp hbig hs (by positivity) hdec
  obtain ⟨σ, hσ, hinv, hmix⟩ := hr
  let μ := (kernel S R : Layer V m → Prob V)
  let A := matrix μ s
  have ha (d : ℕ) (e : Entry V m s) : |A d e| ≤ 1 := entry_le (μ e.1) d e.2.1 e.2.2
  obtain ⟨G, hG, he⟩ := concentration him hmn hsd hdn σ hinv hmix A ha (error n)
    (error n ^ 2) (pow_pos (exp_pos _) _) hcost
  refine ⟨G, hG, fun P hP => ?_⟩
  let p := moved him hmn μ σ P
  let q := moved him hmn μ (Prob.unif V) P
  have hp1 : p.w 1 ≤ 1 / 2 := by
    rw [H.hT] at hmt
    refine (moved_one (S:=S) (R:=R) him hmn σ P hn).trans ?_
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : 1 ≤ (n : ℝ) := by linarith only [hn']
    have hx := rpow_le_rpow_of_exponent_le h₁ (show (m : ℝ)-exponent S R ≤
      -1 by linarith only [hmt])
    rw [rpow_neg_one,← one_div] at hx
    exact hx.trans (one_div_le_one_div_of_le (by norm_num) hn')
  refine pair P p q hp1 hn (by change s ≤ n; omega) ?_ ?_
    (moved_symm him hmn μ P) hns hcost' ?_
  · intro g hg
    have hx := moved_mem (R:=R) him hmn h.symm σ P g hg
    exact ⟨hx.1, hx.2 hσ⟩
  · exact fun g hg => (moved_mem (R:=R) him hmn h.symm (Prob.unif V) P g hg).1
  · intro d hd z t
    unfold p q
    rw [entry_moved, entry_moved]
    exact he P hP d hd z t

end Plateau
end Entropy
end
end PolyDiam.ManyStep

end

-- PolyManyLoss
section

/-! # A constant loss bound for a single random word -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}

open Eleven Five _root_.BabaiDiameter.Complement
namespace Plateau
variable (H : Plateau S R T)
include H

theorem loss_bound {P : Tuple V i} (hi : (i : ℝ) ≤ (1 - 1 / 10 ^ 8) * T)
    (W : Witness S R P) (hX : Fintype.card V + 12 ≤ 3 * (outside P).card) :
    meanLoss (ballLaw S R) P ≤ 2 * (1 / 10 ^ 10) * log (Fintype.card V) * (outside P).card := by
  let α := (1 : ℝ) / 10 ^ 10
  let b : ℕ := 10 ^ 13
  have hn := H.hn
  have hT := H.hT
  have hv := H.hv
  have hs := H.H.symm
  have hL := H.H.large
  have hsmall := H.small
  have hp := H.hp
  have hbig := Anchor.long_log H.H.pos H.H.logs
  have hα : 0 < α := by unfold α; positivity
  have hal : 1000000 ≤ α * log (Fintype.card V) := by unfold α; linarith only [hbig]
  have hb : 100 * (b : ℝ) ≤ log (Fintype.card V) := by
    unfold b; push_cast; linarith only [hbig]
  have hba : 1000 ≤ b * α := by norm_num [α, b]
  have hb' : 4 * (b : ℝ) + 8 ≤ T-i := by
    unfold b; push_cast; linarith only [hi, H.ht]
  have hg : 4 * (b : ℝ) * growth * (1 / 10 ^ 13) * T ≤ T-i := by
    unfold b growth; push_cast; linarith only [hi, hp]
  have hN : 0 < ((outside P).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hαN : 20 ≤ α * (outside P).card := by
    have hX' : (Fintype.card V : ℝ) + 12 ≤ 3 * (outside P).card := by exact_mod_cast hX
    have hl := log_le_sub_one_of_pos (zero_lt_one.trans hn)
    linarith only [mul_le_mul_of_nonneg_left hX' hα.le,
      mul_le_mul_of_nonneg_left hl hα.le, hal, hα]
  by_contra! hbad
  obtain ⟨C, hc, hcl, u, hu⟩ := translate_weight hn hs hα hN hbad
  have hc' := lemma_eight W hu (zero_lt_one.trans hn) hL hX hαN hs hsmall hc hb hba
  have Hball (r : ℕ) : 0 < ((ball S r).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_, WordBall.one_mem S r⟩)
  have hC : 0 < (C.card : ℝ) := pos_of_mul_pos_right
    ((mul_pos hα (Hball R)).trans_le hcl) (Nat.cast_nonneg _)
  have hA : 0 < ((fixball S (8 * R) P).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1, mem_fixball.mpr ⟨WordBall.one_mem _ _, fun _ => rfl⟩⟩)
  have he' : log (ball S R).card = T * log (Fintype.card V) := by
    rw [hT, exponent, div_mul_cancel₀ _ (log_pos hn).ne']
  have hI : log (imagesOf S R P).card ≤ i * log (Fintype.card V) :=
    sub_nonneg.mp (deficit_nn S R P)
  exact HexPrefix.contradiction hL hα hal hb' hg hA (Hball R) hC (Hball (9 * R))
    (image_pos S R P) he' hI hv hcl (by exact_mod_cast hc')
    (by exact_mod_cast count_translate S R P)

variable (hi : (i : ℝ) ≤ (1 - 1 / 10 ^ 8) * T)

include hi in
theorem mean :
    av (fun P : Tuple V i => meanLoss (ballLaw S R) P) ≤
      3 * (1 / 10 ^ 10) * log (Fintype.card V) * (Fintype.card V-i : ℕ) := by
  let N := ((Fintype.card V-i : ℕ) : ℝ)
  let L := log (Fintype.card V)
  let c := (1 : ℝ) / 10 ^ 10
  let p := ballLaw S R
  obtain ⟨hX, hkn⟩ := H.space (i := i) (by linarith only [hi, H.hp])
  obtain ⟨G, hG, hgood⟩ := H.local_model hi
  have hc : 0 < c := by unfold c; positivity
  have hbig : 1000000 ≤ c * log (Fintype.card V) := by
    unfold c
    linarith only [Anchor.long_log H.H.pos H.H.logs]
  let B := univ \ G
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hl : 0 < L := H.H.pos
  have hh (P : Tuple V i) :
      meanLoss p P ≤ 2 * c * L * N + (if P ∈ B then L * N else 0) := by
    split
    · exact (loss_trivial H.hn p P).trans (le_add_of_nonneg_left (by positivity))
    · rename_i hp
      have hP : P ∈ G := by simpa [B] using hp
      obtain ⟨W⟩ := hgood P hP
      have he : (outside P).card = Fintype.card V-i := by
        rw [← Fintype.card_coe, Complement.card]
      rw [add_zero]
      unfold N
      rw [← he]
      exact H.loss_bound hi W (by rw [he]; exact hX)
  have hb : (B.card : ℝ) ≤ c * size V i := by
    have he := small_error (zero_lt_one.trans H.hn) H.H.large
    have he' : error (Fintype.card V) ≤ c := by
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans H.hn)
      linarith only [he, hbig, mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (zero_lt_one.trans H.hn)) hc.le, hc]
    exact hG.trans (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _))
  unfold av
  apply (inv_mul_le_iff₀ (size_pos hkn)).mpr
  refine (sum_le_sum (s := univ) fun P _ => hh P).trans ?_
  rw [sum_add_distrib,← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul]
  change size V i * (2 * c * L * N) + (B.card : ℝ) * (L * N) ≤ size V i * (3 * c * L * N)
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hl.le hn)]

theorem input {k : ℕ} (hk : k ≤ Fintype.card V) (j : Fin k)
    (hj : (j.val : ℝ) ≤ (1 - 1 / 10 ^ 8) * T) : Input (ballLaw S R) j ((1 / 10 ^ 9)) := by
  let p := ballLaw S R
  let f (P : Tuple V j.val) (x : V) :=
    p.E (fun g => loss (Fintype.card V) (row p (points P) g x))
  have hh := (av_next hk j f).trans_le (H.mean hj)
  have hn : 0 < ((Fintype.card V-j.val : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (j.isLt.trans_le hk))
  have hc : (0 : ℝ) < 1 / 10 ^ 10 := by positivity
  have he : av (fun X => f (first X j) (X j)) ≤ (1 / 10 ^ 9) * log (Fintype.card V) := by
    apply le_of_mul_le_mul_left _ hn
    refine hh.trans ?_
    have hp := mul_pos (mul_pos hc H.H.pos) hn
    linarith only [hp]
  unfold av at he
  have h := (inv_mul_le_iff₀ (size_pos hk)).mp he
  simp only [f, points, first_set] at h
  exact h

end Plateau
end Entropy
end
end PolyDiam.ManyStep

end

-- PolyManyDeficit
section

/-! # The entropy loss telescopes along a uniformly sampled tuple -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}

open Eleven

lemma guess_row (p : Prob V) (X : Tuple V k) (j : Fin k) (g : Perm V)
    (hg : p.w g ≠ 0) (y : V) :
    guess p X j g y = row p (pre X j) g (X j) y := by
  have he (b : Perm V) : same (pre X j) g b ↔ agree X j.val g b := by
    refine ⟨fun h i hi => h _ (pre_mem X j i hi),?_⟩
    intro h z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact h i (mem_filter.mp hi).2
  have hf : part p (pre X j) g = mass p X j.val g := by
    simp only [part, he, mass, fiber, sum_filter]
  have hp := part_pos p (pre X j) g (lt_of_le_of_ne (p.nonneg g) hg.symm)
  simp only [row, fresh, hp,↓reduceIte]
  rw [guess, fiber, sum_filter, sum_div]
  simp only [hf, he]
  apply sum_congr rfl
  intro b _
  split_ifs <;> simp

lemma mean_score (hn : 1 < (Fintype.card V : ℝ)) (p : Prob V) (X : Tuple V k) (j : Fin k) :
    p.E (HexPrefix.score p X j) ≤ p.E (fun g => loss (Fintype.card V) (row p (pre X j) g (X j)))
      := by
  have hl := log_pos hn
  have hw := weight_identity p (first X j) (X j)
  simp only [points, first_set] at hw
  rw [← (eq_div_iff hl.ne').mp hw]
  change (Mean.law p).E _ ≤ (Mean.law p).E _ * _
  rw [← Mean.right]
  refine Mean.mono_on _ fun g hg => ?_
  rw [HexPrefix.score, guess_row p X j g hg, logWeight, div_mul_cancel₀ _ hl.ne', points, first_set]
  exact le_max_right _ _

namespace Plateau
variable (H : Plateau S R T)
include H

theorem deficit_total (hk : (k : ℝ) ≤ (1 - 1 / 10 ^ 8) * T) :
    ∑ X : Tuple V k, deficit S R X ≤ size V k * ((1 / 10 ^ 9) * k * log (Fintype.card V)) := by
  have hkn := (H.space (i := k) (by linarith only [hk, H.hp])).2
  refine (sum_le_sum (s := univ) fun X _ => deficit_score (zero_lt_one.trans H.hn)
    (uniform_ball S R).1 X).trans ?_
  rw [sum_comm]
  refine le_trans (b := ∑ _ : Fin k, size V k * ((1 / 10 ^ 9) * log (Fintype.card V))) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    exact (sum_le_sum (s := univ) fun X _ => mean_score H.hn (Five.ballLaw S R) X j).trans
      (H.input hkn j ((Nat.cast_le.mpr j.isLt.le).trans hk))
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  exact le_of_eq (by ring)

end Plateau
end Entropy
end
end PolyDiam.ManyStep

end

-- PolyManyPopular
section

/-! # At least half the prefixes have many images -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}

open Eleven

/-- The threshold given by `n ^ ((1-1 / 10 ^ 7) * T)`. -/
def threshold (n T : ℝ) := n ^ ((1-1 / 10 ^ 7) * T)
/--
The filtered set `univ.filter fun X : Tuple V j => threshold (Fintype.card V) T ≤ ((imagesOf
S R X).card : ℝ)` used by `Entropy`.
-/
def popular (S : Finset (Perm V)) (R j : ℕ) (T : ℝ) :=
  univ.filter fun X : Tuple V j => threshold (Fintype.card V) T ≤ ((imagesOf S R X).card : ℝ)

namespace Plateau
variable (H : Plateau S R T)
include H

theorem popularity (hk : (k : ℝ) ≤ (1 - 1 / 10 ^ 8) * T)
    (hk' : (1 - 1 / 10 ^ 8) * T < (k : ℝ) + 1) :
    size V k ≤ 2 * (popular S R k T).card := by
  let A := popular S R k T
  let B := univ \ A
  let n := (Fintype.card V : ℝ)
  let u := (1 / 10 ^ 8 : ℝ) * T * log n
  have h₁ : 0 < n := zero_lt_one.trans H.hn
  have hL : 0 < log n := H.H.pos
  have hu : 0 < u := mul_pos (mul_pos (by norm_num) H.hp) hL
  have hbad (P : Tuple V k) (hP : P ∈ B) : u ≤ deficit S R P := by
    have hh : ((imagesOf S R P).card : ℝ) < threshold n T :=
      lt_of_not_ge (fun h => (mem_sdiff.mp hP).2 (mem_filter.mpr ⟨mem_univ _, h⟩))
    have he := log_lt_log (image_pos S R P) hh
    rw [threshold, Real.log_rpow h₁] at he
    have h : (1 / 10 ^ 8) * T ≤ (k : ℝ)-(1-1 / 10 ^ 7) * T := by linarith only [hk', H.ht]
    change (1 / 10 ^ 8) * T * log n ≤ (k : ℝ) * log n - log (imagesOf S R P).card
    linarith only [he, mul_le_mul_of_nonneg_right h hL.le]
  have hs : (B.card : ℝ) * u ≤ size V k * (u / 2) := by
    calc
      _ = ∑ _ ∈ B, u := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ B, deficit S R P := sum_le_sum hbad
      _ ≤ ∑ P, deficit S R P := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) fun P _ _ => deficit_nn _ _ P
      _ ≤ _ := by
        refine (H.deficit_total hk).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        change 1 / 10 ^ 9 * k * log n ≤ (1 / 10 ^ 8) * T * log n / 2
        linarith only [mul_le_mul_of_nonneg_right hk hL.le, mul_pos H.hp hL]
  have he : (A.card : ℝ) + B.card = size V k := by
    unfold B
    rw [← Nat.cast_add, card_sdiff_of_subset (subset_univ _), card_univ,
      Nat.add_sub_of_le (card_le_univ _)]
  change size V k ≤ 2 * (A.card : ℝ)
  have hb : (B.card : ℝ) ≤ size V k / 2 :=
    (mul_le_mul_iff_left₀ hu).mp (by linarith only [hs])
  linarith only [he, hb]

end Plateau
end Entropy
end
end PolyDiam.ManyStep

end

-- PolyManyIncidence
section

/-! # Large fixed sets meet many of the popular prefixes -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}

variable {σ : Prob V} {δ : ℝ}

/-- The occupation given by `(Mean.law σ).E fun g => gate (regions w) (onTuple i g⁻¹ P)`. -/
def occupation (σ : Prob V) (w : Perm V) (P : Tuple V i) :=
  (Mean.law σ).E fun g => gate (regions w) (onTuple i g⁻¹ P)

lemma occupancy (h : Flat σ i δ) (hd : 0 ≤ δ)
    (G : Finset (Tuple V i)) (hG : size V i ≤ 2 * G.card) (w : Perm V) :
    (G.card : ℝ) * (rho i (regions w) - 2 * δ) ≤ ∑ P ∈ G, occupation σ w P := by
  let Z (P : Tuple V i) := rho i (regions w) - occupation σ w P
  have h₂ : (∑ P ∈ G, Z P ^ 2) ≤ 2 * G.card * δ ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
    simp only [Z, sub_sq_comm (rho i (regions w))]
    exact (h (regions w)).trans (mul_le_mul_of_nonneg_right hG (sq_nonneg _))
  have h₃ : (∑ P ∈ G, Z P) ≤ G.card * (2 * δ) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (sq_sum_le_card_mul_sum_sq (s := G) (f := Z)).trans ?_
    exact (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans
      (by linarith only [sq_nonneg ((G.card : ℝ) * δ)])
  rw [show (∑ P ∈ G, Z P) = G.card * rho i (regions w) - ∑ P ∈ G, occupation σ w P by
    simp only [Z, sum_sub_distrib, sum_const, nsmul_eq_mul]] at h₃
  linarith only [h₃]

namespace Plateau
variable (H : Plateau S R T)
include H

lemma power_cap {j : ℕ} (hj : (j : ℝ) ≤ PolyDiam.gate (Fintype.card V)) :
    j ≤ Fintype.card V ∧ 4 * (j : ℝ) ^ 2 ≤ Fintype.card V ∧
    (j : ℝ) + 1 ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 100) := by
  let n := (Fintype.card V : ℝ)
  have hn := H.hn
  have hn' := zero_lt_one.trans hn
  have h₀ : 4 ≤ PolyDiam.gate (Fintype.card V) := by linarith only [H.ht, H.high]
  have h₁ : n ^ ((9 : ℝ) / 10) ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hn.le
      (by norm_num : (9 : ℝ) / 10 ≤ 1)).trans_eq (Real.rpow_one _)
  obtain ⟨_, h₂, h₃⟩ := wide_number hn.le h₀ hj (Nat.cast_nonneg _) h₁
  refine ⟨Nat.cast_le.mp h₂, h₃,?_⟩
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hn.le
    (by norm_num : (1 : ℝ) / 10000 + 1 / 10000 ≤ 1 / 100))
  rw [Real.rpow_add hn']
  unfold PolyDiam.gate at *
  nlinarith only [h₀, hj]

lemma lower (hσ : Precise σ k) (hk : 1000 ≤ k) (hk' : (k : ℝ) ≤ PolyDiam.gate (Fintype.card V))
    (hi : (i : ℝ) ≤ T) (G : Finset (Tuple V i)) (hG : size V i ≤ 2 * G.card)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ tau) (hc : a * T ≤ k / 8)
    (w : Perm V) (hw : (Fintype.card V : ℝ) ^ (1 - a) ≤ (fixed w : ℝ)) :
    (G.card : ℝ) * ((Fintype.card V : ℝ) ^ (-a * T) / 2) ≤ ∑ P ∈ G, occupation σ w P := by
  let n := (Fintype.card V : ℝ)
  have hn := H.hn
  have hn₀ := zero_lt_one.trans hn
  have hn' : 12 ≤ n := by
    unfold n
    exact_mod_cast (show 12 ≤ Fintype.card V by have := H.H.degree; omega)
  obtain ⟨hk₁, _, hk₃⟩ := H.power_cap hk'
  obtain ⟨hi₁, hi₂, hi₃⟩ := H.power_cap (hi.trans H.high)
  have h := (compare hσ hn' (by omega) hk₁ (by linarith only [hk₃]) hi₁ hi₂ hi₃).1
  refine le_trans ?_ (occupancy h (by positivity) G hG w)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h₀ : 4 ≤ n ^ ((1 : ℝ) / 10000) := by
    change 4 ≤ PolyDiam.gate (Fintype.card V)
    linarith only [H.high, H.ht]
  obtain ⟨hf, hf', hf''⟩ := wide_number hn.le h₀ (hi.trans H.high) (Nat.cast_nonneg _)
    ((Real.rpow_le_rpow_of_exponent_le hn.le
      (by unfold tau at ha'; linarith only [ha'] : (9 : ℝ) / 10 ≤ 1-a)).trans hw)
  have hρ : (3 / 4) * n ^ (-a * T) ≤ rho i (regions w) := by
    refine le_trans ?_ (rho_lo _ hf (Nat.cast_le.mp hf') hf'')
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have he : n ^ (-a) ≤ (fixed w : ℝ) / n := by
      rw [le_div_iff₀ hn₀,← Real.rpow_add_one hn₀.ne', neg_add_eq_sub]
      exact hw
    refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg hn₀.le _) he i)
    rw [← Real.rpow_mul_natCast hn₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hn.le
      (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr ha.le))
  have he : 8 * n ^ (-(k : ℝ) / 5) ≤ n ^ (-a * T) := by
    apply slack hn.le (by linarith only [hn'])
    have hk₀ : (1000 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hc, hk₀]
  change n ^ (-a * T) / 2 ≤ rho i (regions w)-2 * n ^ (-(k : ℝ) / 5)
  linarith only [hρ, he]

end Plateau
end Entropy
end
end PolyDiam.ManyStep

end

-- PolyManyPacking
section

/-! # Packing fixed-point incidences by conjugation -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}

open Eleven
variable {D : Finset (Perm V)} {σ : Prob V}

/-- The filtered set `D.filter fun w => ∀ j, (onTuple i g⁻¹ P) j ∈ regions w` used by `Entropy`. -/
def hits (D : Finset (Perm V)) (g : Perm V) (P : Tuple V i) :=
  D.filter fun w => ∀ j, (onTuple i g⁻¹ P) j ∈ regions w

lemma packing (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hD : D ⊆ ball S (10 * R))
    (g : Perm V) (hg : g ∈ ball S R) (P : Tuple V i) :
    (imagesOf S R P).card * (hits D g P).card ≤ (ball S (30 * R)).card := by
  let Y := imagesOf S R P
  let A := hits D g P
  have hy (y : ↥Y) : ∃ u ∈ ball S R, onTuple i u P = y.val := mem_image.mp y.property
  choose u hu he using hy
  let f : ↥Y × ↥A → ↥(ball S (30 * R)) :=
    fun p => ⟨u p.1 * g * p.2.val * g⁻¹, ball_mono (by omega : R + R + 10 * R + R ≤ 30 * R)
      (WordBall.mul_mem (WordBall.mul_mem (WordBall.mul_mem (hu p.1) hg)
        (hD (mem_filter.mp p.2.property).1)) (inv_mem hs hg))⟩
  have hf (p : ↥Y × ↥A) : onTuple i (f p).val P = p.1.val := by
    rw [← he]
    refine Function.Embedding.ext fun j => ?_
    have h₁ : p.2.val (g.symm (P j)) = g.symm (P j) :=
      (mem_filter.mp ((mem_filter.mp p.2.property).2 j)).2
    change u p.1 (g (p.2.val (g.symm (P j)))) = u p.1 (P j)
    rw [h₁, apply_symm_apply]
  have hi : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    have hxy : x = y := Subtype.ext ((hf (x, a)).symm.trans
      ((congrArg (fun t => onTuple i t.val P) h).trans (hf (y, b))))
    subst y
    have hh : u x * g * a.val * g⁻¹ = u x * g * b.val * g⁻¹ := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (mul_right_cancel hh)))
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hi

lemma upper (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hD : D ⊆ ball S (10 * R))
    (hσ : σ.Supported S R) (P : Tuple V i) (hP : P ∈ popular S R i T) :
    threshold (Fintype.card V) T * (∑ w ∈ D, occupation σ w P) ≤ (ball S (30 * R)).card := by
  have he (g : Perm V) :
      (∑ w ∈ D, gate (regions w) (onTuple i g⁻¹ P)) = ((hits D g P).card : ℝ) := by
    simp only [gate,← sum_filter, hits, sum_const, nsmul_eq_mul, mul_one]
  unfold occupation
  simp only [Mean.expectation]
  rw [← Four.Dist.e_sum σ D (fun w g => gate (regions w) (onTuple i g⁻¹ P))]
  simp only [he]
  change _ * (Mean.law σ).E _ ≤ _
  rw [← Mean.left,← (Mean.law σ).const (((ball S (30 * R)).card : ℝ))]
  refine Mean.mono_on _ fun g hg => ?_
  exact le_trans (mul_le_mul_of_nonneg_right (mem_filter.mp hP).2 (Nat.cast_nonneg _))
    (by exact_mod_cast packing hs hD g (hσ g hg) P)

theorem Plateau.count (H : Plateau S R T) (hD : D ⊆ ball S (10 * R))
    (hσ : Precise σ k) (hσ' : σ.Supported S R)
    (hk : 1000 ≤ k) (hk' : (k : ℝ) ≤ PolyDiam.gate (Fintype.card V))
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ tau) (hc : a * T ≤ k / 8)
    (hw : ∀ w ∈ D, (Fintype.card V : ℝ) ^ (1 - a) ≤ (fixed w : ℝ)) :
    threshold (Fintype.card V) T * (D.card * ((Fintype.card V : ℝ) ^ (-a * T) / 2)) ≤
    ((ball S (30 * R)).card : ℝ) := by
  let i := ⌊(1-1 / 10 ^ 8) * T⌋₊
  let G := popular S R i T
  have hi : (i : ℝ) ≤ (1-1 / 10 ^ 8) * T := Nat.floor_le (by linarith only [H.hp])
  have hi' : (i : ℝ) ≤ T := by linarith only [hi, H.hp]
  have hG := H.popularity hi (Nat.lt_floor_add_one _)
  have hG₀ : 0 < (G.card : ℝ) := by
    have h₀ := HexPrefix.size_pos (H.space hi').2
    unfold G
    linarith only [hG, h₀]
  have hl := sum_le_sum (s := D) fun w h => H.lower hσ hk hk' hi' G hG ha ha' hc w (hw w h)
  have hu := sum_le_sum (s := G) fun P h => upper H.H.symm hD hσ' P h
  rw [sum_const, nsmul_eq_mul, sum_comm] at hl
  rw [sum_const, nsmul_eq_mul,← mul_sum] at hu
  have ht : 0 ≤ threshold (Fintype.card V) T := by unfold threshold; positivity
  apply (mul_le_mul_iff_right₀ hG₀).mp
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hl ht).trans hu)

end Entropy
end
end PolyDiam.ManyStep

end

-- PolyManyLimit
section

/-! # A4. An upper bound on the family of very large fixed sets -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

namespace Entropy
open Diameter WordBall Sixteen Hexagon Hexagon.Induct Hexagon.Anchor HexPrefix

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {R i k : ℕ} {T : ℝ}

lemma volume_power (h : Frame S) (R : ℕ) :
    ((ball S R).card : ℝ) = (Fintype.card V : ℝ) ^ exponent S R := by
  have hp : 0 < ((ball S R).card : ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1, WordBall.one_mem _ _⟩)
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.nine_le)
  rw [exponent, Real.rpow_def_of_pos hn, mul_div_cancel₀ _ h.pos.ne', Real.exp_log hp]

theorem setup {U : ℕ} (h : Start S U) (hu : U ≤ R)
    (ht : exponent S R ≤ PolyDiam.gate (Fintype.card V))
    (hs : ¬Small S (30 * R))
    (hg : ((ball S (30 * R)).card : ℝ) ≤ ((ball S R).card : ℝ) ^ (1 + (1 : ℝ) / 10 ^ 26)) :
    Plateau S R (exponent S R) := by
  have hh := h.volume.trans (exp_mono S h.frame.large hu)
  have hl : log (Fintype.card V) ^ 4 ≤ (mark (Fintype.card V) : ℝ) := Nat.le_ceil _
  have hp : (0 : ℝ) < mark (Fintype.card V) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by decide) (mark_large h.frame))
  have hn : 1 < (Fintype.card V : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide) h.frame.nine_le : 1 < Fintype.card V)
  refine ⟨h.frame, rfl, by linarith only [hl, hh, hp], ht,?_,?_, h.law.mono hu le_rfl
    (mark_bounds h.frame).2.2.1⟩
  · rintro ⟨w, hw, hne, hcard⟩
    exact hs ⟨w, ball_mono (by omega) hw, hne, hcard⟩
  have hb : 1 < ((ball S R).card : ℝ) := by
    rw [volume_power h.frame]
    exact Real.one_lt_rpow hn (by linarith only [hh, hp])
  exact lt_of_le_of_lt ((Nat.cast_le.mpr (card_le_card (ball_mono (by omega)))).trans hg)
    (Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num [growth]))

lemma no_count {n T a C : ℝ} (hn : 2 ≤ n) (ht : 10 ^ 24 ≤ T)
    (ha : a ≤ tau) (hc : n ^ (T / 250000) ≤ C) :
    n ^ (T * (1 + (1 : ℝ) / 10 ^ 26)) < threshold n T * (C * (n ^ (-a * T) / 2)) := by
  have hn₀ : 0 < n := by linarith only [hn]
  have ht₀ : 0 < T := by linarith only [ht]
  have hn' : 1 < n := by linarith only [hn]
  unfold threshold
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
  rw [← mul_div_assoc,← mul_div_assoc, lt_div_iff₀ (by norm_num),
    ← Real.rpow_add hn₀,← Real.rpow_add hn₀]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (by positivity)) ?_
  rw [← Real.rpow_add_one hn₀.ne']
  apply Real.rpow_lt_rpow_of_exponent_lt hn'
  unfold tau at ha
  linarith only [ht, mul_le_mul_of_nonneg_right ha ht₀.le]

theorem limit {U : ℕ} (h : Start S U) (hu : U ≤ R)
    (hk : mark (Fintype.card V) ≤ k) (hk' : (k : ℝ) ≤ PolyDiam.gate (Fintype.card V))
    (ht : exponent S R ≤ PolyDiam.gate (Fintype.card V)) (he : ExactAt S R k)
    (hs : ¬Small S (30 * R))
    (hg : ((ball S (30 * R)).card : ℝ) ≤ ((ball S R).card : ℝ) ^ (1 + (1 : ℝ) / 10 ^ 26)) :
    Limit S R k := by
  have H := setup h hu ht hs hg
  obtain ⟨σ, hσ, hp⟩ := he
  intro D a ha ha' hd hD hf
  by_contra! hneg
  have hk₀ : 1000 ≤ k := by have := mark_large h.frame; omega
  have hn : 2 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card V from le_trans (by decide) h.frame.nine_le)
  have h₁ := (H.count hd hp hσ hk₀ hk' ha ha' hneg.le hf).trans hg
  rw [volume_power h.frame,← Real.rpow_mul (Nat.cast_nonneg _)] at h₁
  exact (no_count hn H.ht ha' hD).not_ge h₁

end Entropy
end
end PolyDiam.ManyStep

end

end

-- PolyFixedPoints.lean
section

-- PolyOrbitLaw
section

/-! # An almost uniform choice of a conjugate

For a local test of a conjugate, partition by all preimages of the
test set. In each summand the test on the conjugating permutation
then needs at most twice as many coordinates.
-/
namespace PolyDiam.ManyStep.Orbit
open Equiv Finset Law LowDegree Hexagon Hexagon.Anchor Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-- The sum defining the conjugates in the orbit calculation. -/
def conjugates (p : Prob V) (a : Perm V) : Prob V where
  w h := ∑ g, if g * a * g⁻¹ = h then p.w g else 0
  nonneg h := sum_nonneg fun g _ => by
    split
    · exact p.nonneg _
    · exact le_rfl
  total := by
    rw [sum_comm]
    simpa only [sum_ite_eq, mem_univ,↓reduceIte] using p.total

lemma conj_mean (p : Prob V) (a : Perm V) (f : Perm V → ℝ) :
    (conjugates p a).E f = p.E (fun g => f (g * a * g⁻¹)) := by
  simp only [Prob.E, conjugates, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ,↓reduceIte]

lemma conj_support {p : Prob V} {a h : Perm V} (hh : (conjugates p a).w h ≠ 0) :
    ∃ g, p.w g ≠ 0 ∧ g * a * g⁻¹ = h := by
  obtain ⟨g, _, hg⟩ := exists_ne_zero_of_sum_ne_zero hh
  split at hg
  · exact ⟨g, hg, by assumption⟩
  exact (hg rfl).elim

lemma conj_invariant (a t h : Perm V) :
    (conjugates (Prob.unif V) a).w (t * h * t⁻¹) = (conjugates (Prob.unif V) a).w h := by
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => ?_
  change (if g * a * g⁻¹ = h then (Prob.unif V).w g else 0) =
    (if t * g * a * (t * g)⁻¹ = t * h * t⁻¹ then (Prob.unif V).w (t * g) else 0)
  simp only [show t * g * a * (t * g)⁻¹ = t * (g * a * g⁻¹) * t⁻¹ by rw [mul_inv_rev]; simp only
    [mul_assoc],
    mul_left_inj, mul_right_inj]
  rfl

/-- The preimages given by `g⁻¹ x.val`. -/
def preimages (U : Finset V) (g : Perm V) (x : ↥U) := g⁻¹ x.val

/-- The part given by `if preimages U g = z then f (g * a * g⁻¹) else 0`. -/
def part (U : Finset V) (a : Perm V) (f : Perm V → ℝ) (z : ↥U → V) (g : Perm V) :=
  if preimages U g = z then f (g * a * g⁻¹) else 0

lemma partition (U : Finset V) (p : Prob V) (a : Perm V) (f : Perm V → ℝ) :
    (conjugates p a).E f = ∑ z, p.E (part U a f z) := by
  rw [conj_mean,← e_sum]
  simp only [part, sum_ite_eq, mem_univ,↓reduceIte]

omit [Fintype V] [DecidableEq V] in
lemma preimages_iff (U : Finset V) (g : Perm V) (z : ↥U → V) :
    preimages U g = z ↔ ∀ x, x.val = g (z x) := by
  rw [funext_iff]
  exact forall_congr' fun _ => g.symm_apply_eq

omit [Fintype V] in
lemma part_local {U : Finset V} {f : Perm V → ℝ} (hf : localOn U f)
    (a : Perm V) (z : ↥U → V) :
    LocalOn (univ.image z ∪ univ.image (a ∘ z)) (part U a f z) := by
  intro g h he
  have hz (x : ↥U) : g (z x) = h (z x) :=
    he _ (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))
  have heq : preimages U g = z ↔ preimages U h = z := by
    rw [preimages_iff, preimages_iff]
    simp_rw [hz]
  unfold part
  split
  · rename_i hg
    have hh := heq.mp hg
    rw [ite_eq_left hh]
    refine hf _ _ fun x hx => ?_
    have hp : g⁻¹ x = z ⟨x, hx⟩ := congrFun hg ⟨x, hx⟩
    have hp' : h⁻¹ x = z ⟨x, hx⟩ := congrFun hh ⟨x, hx⟩
    simp only [Perm.mul_apply, hp, hp']
    exact he _ (mem_union_right _ (mem_image_of_mem (a ∘ z) (mem_univ (⟨x, hx⟩ : ↥U))))
  · rename_i hg
    exact (ite_eq_right (mt heq.mpr hg)).symm

theorem local_conjugates {p : Prob V} (hp : Precise p k) (a : Perm V)
    (U : Finset V) (hs : 2 * U.card ≤ k) (f : Perm V → ℝ)
    (hf : localOn U f) (hb : ∀ g, |f g| ≤ 1) :
    |(conjugates p a).E f - (conjugates (Prob.unif V) a).E f| ≤
      (Fintype.card V : ℝ) ^ U.card * (Fintype.card V : ℝ) ^ (-100 * (k : ℝ)) := by
  rw [partition U, partition U,← sum_sub_distrib]
  have h (z : ↥U → V) :
      |p.E (part U a f z) - (Prob.unif V).E (part U a f z)| ≤
        (Fintype.card V : ℝ) ^ (-100 * (k : ℝ)) := by
    let T := univ.image z ∪ univ.image (a ∘ z)
    have ht : T.card ≤ k := by
      refine ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le)).trans ?_
      rw [card_univ, Fintype.card_coe,← two_mul]
      exact hs
    refine local_transfer (err_of_close (hp _ ht)) le_rfl (card_le_univ _)
      _ (part_local hf a z) ?_
    intro g
    unfold part
    split
    · exact hb _
    simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun z _ => h z)).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]

end
end PolyDiam.ManyStep.Orbit

end

-- PolyOrbitWitness
section

/-! # Conjugating at the current precision supplies the orbit input -/
namespace PolyDiam.ManyStep.Orbit
open Equiv Finset Real Law LowDegree Hexagon Hexagon.Anchor Hexagon.Induct WordBall
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {n k t W : ℕ}
  {S : Finset (Perm V)} {p : Prob V} {a : Perm V}

lemma mark_room (hl : 100000000 ≤ log n) :
    100 * log n ≤ (mark n : ℝ) ∧ (log n) ^ 2 ≤ (mark n : ℝ) := by
  have h₁ : 100 ≤ log n := by linarith only [hl]
  have h : (log n) ^ 2 ≤ (mark n : ℝ) :=
    (pow_le_pow_right₀ (by linarith only [h₁] : 1 ≤ log n) (by decide : 2 ≤ 4)).trans
      (Nat.le_ceil _)
  exact ⟨le_trans ((mul_le_mul_of_nonneg_right h₁ (by linarith only [h₁])).trans_eq
    (sq (log n)).symm) h, h⟩

lemma precision_price (hn : 0 < n) (hl : 100000000 ≤ log n)
    (ht : t ≤ width n) (hk : mark n ≤ k) :
    2 * t ≤ k ∧ (n : ℝ) ^ t * (n : ℝ) ^ (-100 * (k : ℝ)) ≤ Anchor.error n := by
  have ht' : (t : ℝ) ≤ 11 * log n := by
    refine (Nat.cast_le.mpr ht).trans ?_
    unfold width
    linarith only [hl, Nat.ceil_lt_add_one (by linarith only [hl] : 0 ≤ 10 * log n)]
  have hk' := (mark_room hl).1.trans (Nat.cast_le.mpr hk)
  refine ⟨by exact_mod_cast (show 2 * (t : ℝ) ≤ k by linarith only [ht', hk', hl]),?_⟩
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← rpow_natCast,← rpow_add hp, rpow_def_of_pos hp, Anchor.error, exp_le_exp]
  have hb : (t : ℝ) + -100 * k ≤ -1000 * log n := by linarith only [ht', hk', hl]
  linarith only [mul_le_mul_of_nonneg_left hb (by linarith only [hl] : 0 ≤ log n)]

lemma conj_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W)
    {g : Perm V} (hg : g ∈ ball S W) :
    g * a * g⁻¹ ∈ ball S (3 * W) :=
  ball_mono (by omega : W + W + W ≤ 3 * W) (mul_mem (mul_mem hg ha) (inv_mem hs hg))

theorem model (h : Frame S) (ha : a ∈ ball S W) (hm : a ≠ 1)
    (hsm : ¬ Small S (30 * W)) (hk : mark (Fintype.card V) ≤ k)
    (hp : Precise p k) (hs : p.Supported S W) (P : Tuple V 0) :
    ∃ w : Witness S W P, w.κ = conjugates p a := by
  have hf : 51 * Fintype.card V < 100 * a.supportFinset.card :=
    lt_of_not_ge fun ht => hsm ⟨a, ball_mono (by omega) ha, hm, ht⟩
  have h₁ (σ : Prob V) (g : Perm V) (hg : (conjugates σ a).w g ≠ 0) :
      fixes P g ∧ g.supportFinset.card = a.supportFinset.card := by
    obtain ⟨z, _, rfl⟩ := conj_support hg
    exact ⟨fun j => Fin.elim0 j, conjugate_size z a⟩
  have hs' : (conjugates p a).Supported S (4 * W) := by
    intro g hg
    obtain ⟨z, hz, rfl⟩ := conj_support hg
    exact ball_mono (by omega) (conj_mem h.symm ha (hs z hz))
  have h₂ (U : Finset V) (hU : U.card ≤ width (Fintype.card V))
      (f : Perm V → ℝ) (hF : localOn U f) (hb : ∀ g, |f g| ≤ 1) :
      |(conjugates p a).E f - (conjugates (Prob.unif V) a).E f| ≤
        Anchor.error (Fintype.card V) := by
    obtain ⟨ht, hc⟩ := precision_price ((by decide : 0 < 9).trans_le h.nine_le)
      h.large hU hk
    exact (local_conjugates hp a U ht f hF hb).trans hc
  exact ⟨⟨conjugates p a, conjugates (Prob.unif V) a, a.supportFinset.card, hf, hs',
    h₁ _, h₁ _, fun t _ g => conj_invariant a t g, h₂⟩, rfl⟩

end
end PolyDiam.ManyStep.Orbit

end

-- PolyOrbitBoard
section

/-! # Retaining the support information of the chosen board

For the later count all the selected letters must remain genuine
conjugates of the given element. Keep the positive probability assertion
from the selection step on short orbits.
-/
namespace PolyDiam.ManyStep.Orbit
open Equiv Finset Real Law LowDegree WordBall Twelve _root_.BabaiDiameter.Complement
open Hexagon Hexagon.Anchor Hexagon.Induct Hexagon.Route Hexagon.Route.Path
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n k W R i : ℕ}
  {S : Finset (Perm V)} {p : Prob V} {a : Perm V} {P : Tuple V i}

/-- The existence condition on good used in the orbit argument. -/
def Good (w : Witness S R P) :=
  ∃ k : ℕ, (k : ℝ) ≤ (log (Fintype.card V)) ^ 2 ∧
    ∃ H : List (Perm V), H.length = 100000 ∧
      (∀ g ∈ H, w.κ.w g ≠ 0) ∧
        ∃ (r : Fin k → V) (Y : Finset V), 99 * (Fintype.card V-i) ≤ 100 * Y.card ∧
          ∀ y ∈ Y, ∃ j, (orbits H).r (r j) y

theorem positive_board (w : Witness S R P) (a B : ℝ) (r : ℕ) (hb : 0 < B)
    (hsize : 4 * ((outside P).card : ℝ) ≤ Real.log (Fintype.card V) ^ 2 * B)
    (h : ∀ x ∈ outside P,
      ∑ b : Board V, wt w.κ b * Route.score B (row (outside P) a b r (start x)) ≤ 1 / 200) :
    Good w := by
  let p (b : Board V) x := row (outside P) a b r (start x)
  let F (b : Board V) := ∑ x ∈ outside P, Route.score B (p b x)
  let M := ((outside P).card : ℝ) / 200
  have hu : ∑ b, wt w.κ b * F b ≤ M := by
    unfold F
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum h).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    unfold M
    ring
  obtain ⟨b, hb', hf⟩ := pick (wt w.κ) F M (wt_nn w.κ) (weight_one w.κ) hu
  obtain ⟨k, hk, t, Y, hy, hh⟩ := Route.extract (outside P) (orbits (letters b)) B _ hb hsize (p b)
    (fun x hx => reached (outside P) a b r (start x) hx) hf
  rw [← Fintype.card_coe, Complement.card] at hy
  refine ⟨k, hk, letters b, Path.length b,?_, t, Y, hy, hh⟩
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  exact fun he => hb'.ne' (prod_eq_zero (mem_univ j) he)

theorem cover (h : Frame S) (w : Witness S R P) : Good w := by
  have hbig := long_log h.pos h.logs
  have hn : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.nine_le)
  have hh := w.many
  have hd : (Fintype.card V : ℝ) ≤ 2 * w.d := by
    exact_mod_cast (show Fintype.card V ≤ 2 * w.d by omega)
  have hn' : (Fintype.card V : ℝ) ≤ 2 * N P := by linarith only [hd, (speed w).2.1]
  obtain ⟨c⟩ := Route.costs hn hbig hn' (Nat.cast_le.mpr (card_le_univ (outside P)))
  exact positive_board w (factor w) c.bonus c.r c.start c.count (Path.expectation w c)

theorem short_conjugates (h : Frame S) (ha : a ∈ ball S W) (hm : a ≠ 1)
    (hsm : ¬ Small S (30 * W)) (hk : mark (Fintype.card V) ≤ k)
    (hp : Precise p k) (hs : p.Supported S W) :
    ∃ b : ℕ, (b : ℝ) ≤ log (Fintype.card V) ^ 2 ∧
      ∃ H : List (Perm V), H.length = 100000 ∧
        (∀ g ∈ H, ∃ t ∈ ball S W, t * a * t⁻¹ = g) ∧
          ∃ (r : Fin b → V) (Y : Finset V), 49 * Fintype.card V ≤ 100 * Y.card ∧
            ∀ y ∈ Y, ∃ j, (orbits H).r (r j) y := by
  let P : Tuple V 0 := ⟨Fin.elim0, fun j => Fin.elim0 j⟩
  obtain ⟨w, hw⟩ := model h ha hm hsm hk hp hs P
  obtain ⟨b, hb, H, hH, hg, r, Y, hy, hc⟩ := cover h w
  refine ⟨b, hb, H, hH,?_, r, Y, by omega, hc⟩
  intro g h'
  obtain ⟨t, ht, ht'⟩ := conj_support (show (conjugates p a).w g ≠ 0 by rw [← hw]; exact hg g h')
  exact ⟨t, hs t ht, ht'⟩

end
end PolyDiam.ManyStep.Orbit

end

-- PolyOrbitCount
section

/-! # Counting conjugates by the orbit representatives

A single encoding remembers all the representative images and
all the conjugates simultaneously, without a pigeonhole step.
-/
namespace PolyDiam.ManyStep.Orbit
open Equiv Finset Real Law LowDegree WordBall Twelve
open Hexagon Hexagon.Anchor Hexagon.Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {W b q : ℕ}
  {S : Finset (Perm V)} {a : Perm V}

lemma fixed_formula (a : Perm V) : fixed a = Fintype.card V - a.supportFinset.card := by
  have he : univ.filter (fun x => a x = x) = a.supportFinsetᶜ := by
    ext x; simp [Perm.mem_supportFinset_iff]
  rw [fixed, he, card_compl]

lemma fixed_conjugate (g a : Perm V) : fixed (g * a * g⁻¹) = fixed a := by
  rw [fixed_formula, fixed_formula, conjugate_size]

/--
The filtered set `(ball S (5 * W)).filter (fun g => (Fintype.card V : ℝ) ^ (1-tau) ≤ (fixed g
: ℝ))` used by `Orbit`.
-/
def family (S : Finset (Perm V)) (W : ℕ) :=
  (ball S (5 * W)).filter (fun g => (Fintype.card V : ℝ) ^ (1-tau) ≤ (fixed g : ℝ))

lemma family_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W)
    (hf : (Fintype.card V : ℝ) ^ (1 - tau) ≤ (fixed a : ℝ))
    {g t : Perm V} (hg : g ∈ ball S W) (ht : t ∈ ball S W) :
    g * (t * a * t⁻¹) * g⁻¹ ∈ family S W := by
  refine mem_filter.mpr ⟨?_,?_⟩
  · exact ball_mono (by omega : W + 3 * W + W ≤ 5 * W)
      (mul_mem (mul_mem hg (conj_mem hs ha ht)) (inv_mem hs hg))
  rw [fixed_conjugate, fixed_conjugate]
  exact hf

theorem encoding_count (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hsm : ¬ Small S (30 * W))
    (ha : a ∈ ball S W) (hf : (Fintype.card V : ℝ) ^ (1 - tau) ≤ (fixed a : ℝ))
    (H : List (Perm V)) (hH : ∀ g ∈ H, ∃ t ∈ ball S W, t * a * t⁻¹ = g)
    (r : Fin b → V) (Y : Finset V) (hy : 49 * Fintype.card V ≤ 100 * Y.card)
    (hc : ∀ y ∈ Y, ∃ j, (orbits H).r (r j) y) :
    (ball S W).card ≤ Fintype.card V ^ b * (family S W).card ^ H.length := by
  have hmem (g : ↥(ball S W)) (h : Perm V) (hh : h ∈ H) :
      g.val * h * g.val⁻¹ ∈ family S W := by
    obtain ⟨t, ht, rfl⟩ := hH h hh
    exact family_mem hs ha hf g.property ht
  let code : ↥(ball S W) → (Fin b → V) × (Fin H.length → ↥(family S W)) :=
    fun g => (fun i => g.val (r i), fun j =>
      ⟨g.val * (H.get j) * g.val⁻¹, hmem g _ (H.get_mem j)⟩)
  have hn : ¬ Small S (12 * W) := by
    rintro ⟨z, hz, hz', he⟩
    exact hsm ⟨z, ball_mono (by omega) hz, hz', he⟩
  have hi : Function.Injective code := by
    intro g g' h
    refine Subtype.ext (Last.determined hs hn hy hc
      (ball_mono (by omega) g.property) (ball_mono (by omega) g'.property) ?_ ?_)
    · exact fun i => congrArg (fun t => t.1 i) h
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    exact congrArg (fun t => (t.2 i).val) h
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
    using Fintype.card_le_of_injective code hi

theorem estimate (h : Frame S) (hB : 0 < (family S W).card)
    (hq : q = 100000) (hb : (b : ℝ) ≤ exponent S W / 2)
    (hc : (ball S W).card ≤ Fintype.card V ^ b * (family S W).card ^ q) :
    (Fintype.card V : ℝ) ^ (exponent S W / 200000) ≤ (family S W).card := by
  let n := Fintype.card V
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.nine_le)
  have hl : 0 < log n := h.pos
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hB
  have ha : 0 < ((ball S W).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_, one_mem S W⟩)
  have hh := log_le_log ha (Nat.cast_le.mpr hc)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity),
    log_pow, log_pow, hq, Nat.cast_ofNat] at hh
  have he : log (ball S W).card = exponent S W * log n :=
    (div_mul_cancel₀ _ hl.ne').symm
  rw [he] at hh
  apply (log_le_log_iff (rpow_pos_of_pos hn _) hp).mp
  rw [Real.log_rpow hn]
  change exponent S W * log n ≤ (b : ℝ) * log n + _ at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hb hl.le]

end
end PolyDiam.ManyStep.Orbit

end

-- PolyOrbitAbundance
section

/-! # Page A3, many conjugates with many fixed points

Only the lower volume bound at the original radius and the current
precision are needed. The test excluding small support is unchanged.
-/
namespace PolyDiam.ManyStep
open Equiv Finset Real Law LowDegree WordBall Sixteen Hexagon Hexagon.Induct
open Orbit
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {U W k : ℕ}
  {S : Finset (Perm V)}

theorem sources (h : Start S U) (hw : U ≤ W) (hm : Many S W)
    (hk : mark (Fintype.card V) ≤ k) (he : ExactAt S W k)
    (hs : ¬ Small S (30 * W)) : Sources S W := by
  obtain ⟨a, ha, hne, hf⟩ := hm
  obtain ⟨p, hp, hp'⟩ := he
  obtain ⟨b, hb, H, hH, hH', r, Y, hy, hc⟩ := short_conjugates h.frame ha hne hs hk hp' hp
  have hB : 0 < (family S W).card :=
    card_pos.mpr ⟨a, mem_filter.mpr ⟨ball_mono (by omega) ha, hf⟩⟩
  have hl := h.volume.trans (exp_mono S h.frame.large hw)
  have hb' : (b : ℝ) ≤ exponent S W / 2 := by
    have hh := hb.trans (mark_room h.frame.large).2
    linarith only [hh, hl, Nat.cast_nonneg (α:=ℝ) b]
  have hh := encoding_count h.frame.symm hs ha hf H hH' r Y hy hc
  exact ⟨family S W, filter_subset _ _, estimate h.frame hB hH hb' hh,
    fun _ hx => (mem_filter.mp hx).2⟩

end
end PolyDiam.ManyStep

end

-- PolyManyVerified
section

/-! # A3–A11. The slow step in the presence of many fixed points -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

open Diameter WordBall Sixteen Hexagon Hexagon.Induct

/-- The small saving is retained even across an arbitrarily long gap
between the measured volume and the current precision degree. -/
theorem verified : ∃ n₀ : ℕ, ManySlow n₀ := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (Real.exp (10 ^ 240))
  refine ⟨n₀,?_⟩
  intro V _ _ S U W k hn h hu hm hk hk' ht he hg hs
  have hL : (10 : ℝ) ^ 240 ≤ log (Fintype.card V) := by
    rw [← Real.log_exp ((10 : ℝ) ^ 240)]
    exact Real.log_le_log (Real.exp_pos _) (hn₀.le.trans (Nat.cast_le.mpr hn))
  exact slow h.frame hL hk hk' ht he hs
    (sources h hu hm hk he hs) (Entropy.limit h hu hk hk' ht he hs hg)

end
end PolyDiam.ManyStep

end

end

end BabaiDiameter
