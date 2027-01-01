/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.Dense
public import LeanPool.RationalSlopeExponents.Dilation
public import LeanPool.RationalSlopeExponents.Total

/-!
# From scalar dilation estimates to projection exponents

The transfer loses no factor depending on the cardinality of the input
slope set. Tensor powers are realized inside Q using injective encodings
of finite sets, so scalar bounds on Q itself suffice.
-/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Total

open Slopes.Dense Slopes.Dilation Dilates

variable {U A X Y : Side} {E : Points} {s r : ℚ} {R : List ℚ} {C K : ℕ} {p N : ℝ}

open Classical in
lemma reps (E : Points) (s : ℚ) : ∃ F ⊆ E, F.card = (proj s E).card ∧
    Set.InjOn (fun z : ℚ × ℚ ↦ z.1 + s * z.2) ↑F := by
  let D := proj s E
  have hw (x : ↥D) : ∃ z ∈ E, z.1 + s * z.2 = x.val := mem_image.mp x.property
  choose f hf he using hw
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rw [← he, ← he, h]
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact hf _
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
  · intro z hz t ht h
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp ht
    have hxy : x = y := Subtype.ext (by rw [← he, ← he]; exact h)
    rw [hxy]

open Classical in
lemma common_small (hU : 0 < (U.card : ℝ))
    (ht : p ^ 2 * N ^ 2 ≤ (U.card : ℝ) * A.card)
    (h₁ : ((plus U A).card : ℝ) * p ^ 6 ≤ N)
    (h₂ : ((plus U (scale r A)).card : ℝ) * p ^ 6 ≤ N) (hp : 0 < p)
    (hn : 0 < N) : Good A r (p⁻¹ ^ 14) := by
  have htr : ((minus A (scale r A)).card : ℝ) * U.card ≤
      (plus U A).card * (plus U (scale r A)).card := by
    exact_mod_cast triangle A (scale r A) U
  unfold Good
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hU
  calc
    _ = (((minus A (scale r A)).card : ℝ) * U.card) * p ^ 12 * p ^ 2 := by ring
    _ ≤ (((plus U A).card : ℝ) * (plus U (scale r A)).card) * p ^ 12 * p ^ 2 := by gcongr
    _ = p ^ 2 * ((((plus U A).card : ℝ) * p ^ 6) * (((plus U (scale r A)).card : ℝ) * p ^ 6)) :=
      by ring
    _ ≤ p ^ 2 * (N * N) := by gcongr
    _ ≤ _ := by rwa [← sq, mul_comm (A.card : ℝ)]

open Classical in
lemma output_small (ha : A.Nonempty)
    (h₁ : ((plus U A).card : ℝ) * p ^ 6 ≤ N)
    (h₂ : Good A s ((p⁻¹ ^ 14) ^ C))
    (hp : 0 < p) (hn : 0 < N) :
    ((proj s (U ×ˢ A)).card : ℝ) ≤ N * p⁻¹ ^ (14 * C + 6) := by
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  rw [proj_eq]
  have hu : ((plus U A).card : ℝ) ≤ N * p⁻¹ ^ 6 := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h₁
  apply le_of_mul_le_mul_right _ hA
  apply (plus_triangle U A (scale s A)).trans
  unfold Good at h₂
  apply (mul_le_mul hu h₂ (by positivity) (by positivity)).trans_eq
  rw [pow_add, pow_mul]
  ring

open Classical in
lemma main_count (hb : Bound R s C)
    (hX : (X.card : ℝ) ≤ N) (hY : (Y.card : ℝ) ≤ N)
    (hE : E ⊆ X ×ˢ Y) (ht : 2 * p * N ^ 2 ≤ E.card) (hp : 0 < p) (hp1 : p ≤ 1) (hn : 0 < N)
    (hinj : Set.InjOn (fun z : ℚ × ℚ ↦ z.1 + s * z.2) ↑E)
    (hi : ∀ r : ℚ, r = 0 ∨ r = 1 ∨ r ∈ R → ((proj r E).card : ℝ) ≤ N) :
    N ≤ p⁻¹ ^ (14 * C + 8) := by
  obtain ⟨U, _, A, _, he, ht⟩ := dense hX hY hE ht hp hn
  have hc : p ^ 2 * N ^ 2 ≤ (U.card : ℝ) * A.card := by
    apply he.trans
    exact_mod_cast (card_le_card (rect_sub E U A)).trans_eq (card_product ..)
  have hm : 0 < (U.card : ℝ) * A.card := lt_of_lt_of_le (by positivity) hc
  have hu : 0 < (U.card : ℝ) := pos_of_mul_pos_left hm (by positivity)
  have ha : A.Nonempty := card_pos.mp (by exact_mod_cast pos_of_mul_pos_right hm hu.le)
  have hs (r : ℚ) (hr : r ≠ 0) (h : r = 0 ∨ r = 1 ∨ r ∈ R) :
      ((plus U (scale r A)).card : ℝ) * p ^ 6 ≤ N := by
    rw [← proj_eq]
    exact triples hr hn ht (hi _ h)
  have h₁ := hs 1 (by decide) (Or.inr (Or.inl rfl))
  rw [scale_one] at h₁
  have hk : 1 ≤ p⁻¹ ^ 14 := one_le_pow₀ (one_le_inv₀ hp |>.mpr hp1)
  have hg (r : ℚ) (h : r = 0 ∨ r = 1 ∨ r ∈ R) : Good A r (p⁻¹ ^ 14) := by
    by_cases hz : r = 0
    · subst r; exact (Dilation.zero A).mono hk
    exact common_small hu hc h₁ (hs r hz h) hp hn
  have hv := hb A ha _ hk (hg 1 (Or.inr (Or.inl rfl))) (fun r h ↦ hg r (Or.inr (Or.inr h)))
  have hw := output_small ha h₁ hv hp hn
  have ht' : (rect E U A).card ≤ (proj s (U ×ˢ A)).card := by
    exact card_le_card_of_injOn (fun z : ℚ × ℚ ↦ z.1 + s * z.2)
      (fun _ h ↦ mem_image_of_mem _ (rect_sub E U A h))
      (hinj.mono (show (↑(rect E U A) : Set (ℚ×ℚ)) ⊆ ↑E from rect_sub_E ..))
  have hle := he.trans ((Nat.cast_le.mpr ht').trans hw)
  apply le_of_mul_le_mul_left _ hn
  calc
    N * N = (p ^ 2 * N ^ 2) * p⁻¹ ^ 2 := by rw [inv_pow]; field_simp
    _ ≤ (N * p⁻¹ ^ (14 * C + 6)) * p⁻¹ ^ 2 := by gcongr
    _ = N * p⁻¹ ^ (14 * C + 8) := by rw [mul_assoc, ← pow_add]

open Classical in
lemma weak_gap (hb : Bound R s C) (hE : E.Nonempty) (hK : 1 ≤ K) (hi : Inputs R E K) :
    Real.log K ≤ (14 * (C : ℝ) + 8) * (Real.log 2 + 2 * Real.log K - Real.log (proj s E).card) := by
  obtain ⟨F, hF, hc, hj⟩ := reps E s
  let X := E.image Prod.fst
  let Y := E.image Prod.snd
  have hX : X.card ≤ K := by simpa [X, proj] using hi.2 0 (Or.inl rfl)
  have hY : Y.card ≤ K := hi.1
  have hf : F ⊆ X ×ˢ Y := by
    intro z hz
    exact mem_product.mpr ⟨mem_image_of_mem _ (hF hz), mem_image_of_mem _ (hF hz)⟩
  have hp : 0 < (F.card : ℝ) := by rw [hc]; exact_mod_cast card_pos.mpr (hE.image _)
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  let p := (F.card : ℝ) / (2 * (K : ℝ) ^ 2)
  have hp0 : 0 < p := by unfold p; positivity
  have hp1 : p ≤ 1 := by
    have h : F.card ≤ K ^ 2 := by
      apply (card_le_card hf).trans
      rw [card_product, sq]
      exact Nat.mul_le_mul hX hY
    apply (div_le_iff₀ (by positivity : 0 < 2 * (K : ℝ) ^ 2)).mpr
    have h' : (F.card : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast h
    linarith
  have ht : 2 * p * (K : ℝ) ^ 2 ≤ F.card := by
    unfold p
    apply le_of_eq
    field_simp
  have h (r : ℚ) (hr : r = 0 ∨ r = 1 ∨ r ∈ R) : ((proj r F).card : ℝ) ≤ K := by
    exact_mod_cast (card_le_card (image_mono (fun z : ℚ × ℚ ↦ z.1 + r * z.2) hF)).trans (hi.2 r hr)
  have hm := main_count hb (Nat.cast_le.mpr hX) (Nat.cast_le.mpr hY) hf ht hp0 hp1 hk hj h
  have hl := Real.log_le_log hk hm
  rw [Real.log_pow, Real.log_inv] at hl
  unfold p at hl
  rw [Real.log_div hp.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, hc] at hl
  push_cast at hl
  linarith

open Classical in
/-- The two coordinates of a finite Cartesian product can be encoded by
a single rational linear combination. -/
lemma injective_code (D : Points) :
    ∃ t : ℚ, Set.InjOn (fun z : ℚ × ℚ ↦ z.1 + t * z.2) ↑D := by
  obtain ⟨t, ht⟩ := ((D ×ˢ D).image (fun z ↦ (z.2.1 - z.1.1) / (z.1.2 - z.2.2))).exists_notMem
  refine ⟨t, ?_⟩
  rintro ⟨x, y⟩ hp ⟨u, v⟩ hq h
  change x + t * y = u + t * v at h
  by_cases hv : y = v
  · subst v
    exact Prod.ext (add_right_cancel h) rfl
  exfalso
  apply ht
  refine mem_image.mpr ⟨((x, y), (u, v)), mem_product.mpr ⟨hp, hq⟩, ?_⟩
  change (u - x) / (y - v) = t
  rw [div_eq_iff (sub_ne_zero.mpr hv), mul_sub]
  linarith

open Classical in
/-- The finite set of all scaled sums of a point from E and a point from F. -/
def mix (t : ℚ) (E F : Points) :=
  (E ×ˢ F).image (fun z ↦ (z.1.1 + t * z.2.1, z.1.2 + t * z.2.2))

open Classical in
lemma mix_image (t : ℚ) (E F : Points) (f : ℚ × ℚ → ℚ)
    (hf : ∀ x y : ℚ × ℚ, f (x.1 + t * y.1, x.2 + t * y.2) = f x + t * f y) :
    (mix t E F).image f = (E.image f ×ˢ F.image f).image (fun z ↦ z.1 + t * z.2) := by
  ext w
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h
    obtain ⟨⟨x, y⟩, hu, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨(f x, f y), mem_product.mpr
      ⟨mem_image_of_mem _ (mem_product.mp hu).1, mem_image_of_mem _ (mem_product.mp hu).2⟩,
      (hf x y).symm⟩
  · intro h
    obtain ⟨⟨u, v⟩, hu, rfl⟩ := mem_image.mp h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_product.mp hu).1
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_product.mp hu).2
    exact mem_image.mpr ⟨_, mem_image_of_mem _ (show (x, y) ∈ E ×ˢ F from mem_product.mpr ⟨hx,
      hy⟩), hf x y⟩

open Classical in
lemma mix_proj (t r : ℚ) (E F : Points) :
    proj r (mix t E F) =
      (proj r E ×ˢ proj r F).image (fun z ↦ z.1 + t * z.2) :=
  mix_image t E F (fun z ↦ z.1 + r * z.2) (fun x y ↦ by ring)

open Classical in
lemma mix_inputs {F : Points} {L : ℕ} (t : ℚ) (hi : Inputs R E K) (hj : Inputs R F L) :
    Inputs R (mix t E F) (K * L) := by
  constructor
  · rw [mix_image _ _ _ _ (fun _ _ ↦ rfl)]
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul hi.1 hj.1
  · intro r hr
    rw [mix_proj]
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (hi.2 r hr) (hj.2 r hr)

open Classical in
lemma tensor (s : ℚ) (hE : E.Nonempty) (hi : Inputs R E K) (n : ℕ) :
    ∃ F : Points, F.Nonempty ∧ Inputs R F (K ^ (n + 1)) ∧
      (proj s F).card = (proj s E).card ^ (n + 1) := by
  induction n with
  | zero => exact ⟨E, hE, by simpa, by simp⟩
  | succ n ih =>
    obtain ⟨F, hF, hj, hc⟩ := ih
    obtain ⟨t, ht⟩ := injective_code (proj s F ×ˢ proj s E)
    refine ⟨mix t F E, (hF.product hE).image _, ?_, ?_⟩
    · rw [pow_succ]
      exact mix_inputs t hj hi
    · rw [mix_proj, card_image_of_injOn ht, card_product, hc, pow_succ _ (n + 1)]

open Classical in
lemma remove_constant {a b : ℝ} (h : ∀ n : ℕ, (n + 1 : ℝ) * a ≤ b) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨n, hn⟩ := exists_nat_gt (b / a)
  have he := (div_lt_iff₀ ha).mp hn
  linarith [h n]

open Classical in
theorem transfer (hb : Bound R s C) : Admissible R s (2 - 1 / (14 * (C : ℝ) + 8)) := by
  have hp : 0 < 14 * (C : ℝ) + 8 := by positivity
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    linarith [Nat.cast_nonneg (α := ℝ) C]
  intro E K hE hK hi
  let b := 14 * (C : ℝ) + 8
  have h : Real.log K - b * (2 * Real.log K - Real.log (proj s E).card) ≤ 0 := by
    apply remove_constant (b := b * Real.log 2)
    intro n
    obtain ⟨F, hF, hj, hc⟩ := tensor s hE hi n
    have h := weak_gap hb hF (one_le_pow₀ hK) hj
    rw [hc, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h
    push_cast at h
    unfold b
    linarith
  change _ ≤ (2 - 1 / b) * _
  rw [sub_mul, one_div, inv_mul_eq_div, le_sub_comm, div_le_iff₀ (show 0 < b from hp)]
  linarith

open Classical in
theorem scalar_upper (hb : Bound R s C) : SD R s ≤ 2 - 1 / (14 * (C : ℝ) + 8) :=
  SD_le (transfer hb)

open Classical in
/-- No assumptions about circuits, tensor rank, symmetry, or arithmetic
independence of the slopes enter this estimate. -/
theorem upper {D : ℕ} (hc : Ratio R s D) :
    SD R s ≤ 2 - 1 / (28 * (cost R.length D D : ℝ) + 8) := by
  have h := scalar_upper (ratio_bound hc)
  push_cast at h
  convert h using 1
  congr 3
  ring

open Classical in
theorem strict_general (R : List ℚ) (s : ℚ) : SD R s < 2 := by
  obtain ⟨D, _, hd⟩ := ratio_exists R s
  exact (upper hd).trans_lt (sub_lt_self _ (by positivity))

open Classical in
theorem strict (s : ℚ) : SD [] s < 2 := strict_general [] s

open Classical in
theorem sandwich {D : ℕ} (hc : PositiveComplexity R s D) :
    2 - 6 * (3 * (R.length : ℝ) + 1) * Real.log 2 / D ≤ SD R s ∧
    SD R s ≤ 2 - 1 / (28 * ((D : ℝ) + 1) ^ R.length * (7 * ((D : ℝ) + 1) + 2 + 4 *
      R.length) + 8) := by
  refine ⟨SD_lower hc, ?_⟩
  have h := upper hc.2.1
  unfold cost at h
  push_cast at h
  rwa [mul_assoc (28 : ℝ)]

open Classical in
theorem three_slopes {D : ℕ} (hc : PositiveComplexity [] s D) :
    2 - 6 * Real.log 2 / D ≤ SD [] s ∧ SD [] s ≤ 2 - 1 / (456 * (D : ℝ)) := by
  obtain ⟨hl, hu⟩ := sandwich hc
  simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_add, mul_one, pow_zero,
    add_zero] at hl hu
  refine ⟨hl, hu.trans ?_⟩
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by positivity)
  have h : (1 : ℝ) ≤ D := by exact_mod_cast hc.1
  linarith

end Slopes.Total
