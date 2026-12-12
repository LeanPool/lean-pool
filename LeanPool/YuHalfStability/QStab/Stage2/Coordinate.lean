/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Defs
public import LeanPool.YuHalfStability.QStab.Stage1.Compression

/-!
# Active coordinates, sections, and choice of a splitting coordinate ((M) Section 9.3, Lemma 9.4)

Properties of active coordinates (`IsActive`, `activeSet`) and coordinate sections (`secPlus`,
`secMinus`),
together with (M) Lemma 9.4 (l. 2293-2310): every increasing Boolean function `f` of mean `m = E f`
with at
least four active coordinates has an active coordinate `i` whose first-level Fourier coefficient `x
= f̂({i})`
satisfies `0 < x ≤ b(m)`, and the sections `f₋, f₊` in coordinate `i` have means `m - x` and `m + x`
and strictly
fewer active coordinates than `f`.

Paper reference: `refs/M/qstability_below_one_v6.txt` lines 2284-2310, 2441-2451, 2504.
-/

@[expose] public section

namespace QStab.Sec9

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Cap `b(m)` and domain `Ω` ((M) (9.8), l. 2290-2310) -/

/-- `b(m) ≤ 1 - |m|` for all `m` ((M) l. 2310). -/
theorem bcap_le_one_sub_abs (m : ℝ) : bcap m ≤ 1 - |m| :=
  min_le_right _ _

/-- If `|m| ≤ 1` and `0 ≤ x ≤ b(m)`, then `(m, x) ∈ Ω` and `m ± x ∈ [-1, 1]` ((M) l. 2310, 2347). -/
theorem inOmega_of_le_bcap {m x : ℝ} (hm : |m| ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ bcap m) :
    InOmega m x ∧ |m + x| ≤ 1 ∧ |m - x| ≤ 1 := by
  obtain ⟨hml, hmr⟩ := abs_le.mp hm
  have hb : x ≤ 1 - |m| := hx1.trans (bcap_le_one_sub_abs m)
  have hma : -m ≤ |m| ∧ m ≤ |m| := ⟨neg_le_abs m, le_abs_self m⟩
  refine ⟨⟨hml, hmr, hx0, hx1⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ## Sections and active coordinates ((M) Sec. 9.3, l. 2285-2297, and Sec. 9.5, l. 2441-2506) -/

omit [Fintype ι] in
/-- Sections of a Boolean function are Boolean. -/
theorem isBoolean_secPlus (i : ι) {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    IsBoolean (secPlus i f) :=
  fun x => hB (Function.update x i true)

omit [Fintype ι] in
/-- Sections of a Boolean function are Boolean. -/
theorem isBoolean_secMinus (i : ι) {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    IsBoolean (secMinus i f) :=
  fun x => hB (Function.update x i false)

omit [Fintype ι] in
/-- Sections of an increasing function are increasing ((M) l. 2443). -/
theorem monotone_secPlus (i : ι) {f : (ι → Bool) → ℝ} (hmono : Monotone f) :
    Monotone (secPlus i f) := by
  intro x y hxy
  apply hmono
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, hxy j]

omit [Fintype ι] in
/-- Sections of an increasing function are increasing ((M) l. 2443). -/
theorem monotone_secMinus (i : ι) {f : (ι → Bool) → ℝ} (hmono : Monotone f) :
    Monotone (secMinus i f) := by
  intro x y hxy
  apply hmono
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, hxy j]

omit [Fintype ι] in
/-- For increasing `f`, `f₋ ≤ f₊` pointwise ((M) l. 2443). -/
theorem secMinus_le_secPlus (i : ι) {f : (ι → Bool) → ℝ} (hmono : Monotone f) (x : ι → Bool) :
    secMinus i f x ≤ secPlus i f x := by
  apply hmono
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

omit [Fintype ι] in
/-- `s_i f = (f₊ + f₋) / 2`. -/
theorem secS_eq_secPlus_add_secMinus (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    secS i f x = (secPlus i f x + secMinus i f x) / 2 :=
  rfl

omit [Fintype ι] in
/-- `d_i f = (f₊ - f₋) / 2`. -/
theorem secD_eq_secPlus_sub_secMinus (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    secD i f x = (secPlus i f x - secMinus i f x) / 2 :=
  rfl

private lemma E_secD_eq_fc (i : ι) (f : (ι → Bool) → ℝ) :
    E (secD i f) = fc f {i} := by
  unfold fc
  rw [← Compression.E_secS i (fun x => f x * chi {i} x)]
  congr 1
  funext x
  simp only [secS, secD, chi_singleton, Function.update_self, sgn, ite_true,
    Bool.false_eq_true, ite_false]
  ring

/-- The section means `E f₋ = E f - f̂({i})` and `E f₊ = E f + f̂({i})` ((M) Lemma 9.4, l.
2295-2296, 2307-2308). -/
theorem E_secMinus_and_secPlus (i : ι) (f : (ι → Bool) → ℝ) :
    E (secMinus i f) = E f - fc f {i} ∧ E (secPlus i f) = E f + fc f {i} := by
  have hS := Compression.E_secS i f
  have hD := E_secD_eq_fc i f
  have hm : secMinus i f = fun x => secS i f x + (-1 : ℝ) * secD i f x := by
    funext x; unfold secS secD secMinus; ring
  have hp : secPlus i f = fun x => secS i f x + secD i f x := by
    funext x; unfold secS secD secPlus; ring
  refine ⟨?_, ?_⟩
  · rw [hm, E_add, E_smul, hS, hD]; ring
  · rw [hp, E_add, hS, hD]

/-- For increasing `f`, coordinate `i` is active iff `f̂({i}) > 0` ((M) Proof of Lemma 9.4, l.
2296-2297). -/
theorem isActive_iff_fc_pos {f : (ι → Bool) → ℝ} (hmono : Monotone f) (i : ι) :
    IsActive f i ↔ 0 < fc f {i} := by
  rw [← E_secD_eq_fc]
  have hnn : ∀ x, 0 ≤ secD i f x := fun x => by
    have := secMinus_le_secPlus i hmono x
    unfold secMinus secPlus at this
    unfold secD
    linarith
  constructor
  · rintro ⟨x₀, hx₀⟩
    have hlt : 0 < secD i f x₀ := by
      have hle := secMinus_le_secPlus i hmono x₀
      unfold secMinus secPlus at hle
      unfold secD
      have : f (Function.update x₀ i false) < f (Function.update x₀ i true) :=
        lt_of_le_of_ne hle hx₀.symm
      linarith
    calc (0 : ℝ) = E (fun _ : ι → Bool => 0) := (E_const 0).symm
      _ < E (secD i f) := E_lt_of_le_of_lt hnn x₀ hlt
  · intro hpos
    by_contra hna
    have hna' : ∀ x, f (Function.update x i true) = f (Function.update x i false) :=
      fun x => by_contra fun h => hna ⟨x, h⟩
    have hzero : secD i f = fun _ => 0 := by
      funext x; unfold secD; rw [hna' x, sub_self, zero_div]
    rw [hzero, E_const] at hpos
    exact lt_irrefl 0 hpos

private lemma activeSet_update_ssubset {f : (ι → Bool) → ℝ} {i : ι} (hi : i ∈ activeSet f)
    (b : Bool) : activeSet (fun x => f (Function.update x i b)) ⊂ activeSet f := by
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, hi, ?_⟩
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, IsActive, not_exists,
      not_not]
    intro x
    simp only [Function.update_idem]
  · intro j hj
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, IsActive] at hj ⊢
    rcases hj with ⟨x, hx⟩
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_idem] at hx
      exact absurd rfl hx
    · refine ⟨Function.update x i b, ?_⟩
      rwa [Function.update_comm hji, Function.update_comm hji] at hx

/-- If `i` is active for `f`, both sections `f₋` and `f₊` have strictly fewer active coordinates
than `f`
((M) Proof of Prop. 9.6, l. 2504). -/
theorem card_activeSet_sec_lt {f : (ι → Bool) → ℝ} {i : ι} (hi : i ∈ activeSet f) :
    (activeSet (secMinus i f)).card < (activeSet f).card ∧
      (activeSet (secPlus i f)).card < (activeSet f).card :=
  ⟨Finset.card_lt_card (activeSet_update_ssubset hi false),
    Finset.card_lt_card (activeSet_update_ssubset hi true)⟩

/-! ## (M) Lemma 9.4: choice of a coordinate (l. 2293-2308) -/

private lemma fc_le_one_sub_abs (i : ι) {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    fc f {i} ≤ 1 - |E f| := by
  have ⟨hm, hp⟩ := E_secMinus_and_secPlus i f
  have h1 : (-1 : ℝ) ≤ E (secMinus i f) := by
    simpa [E_const] using E_mono (f := fun _ : ι → Bool => (-1 : ℝ)) (g := secMinus i f) fun x => by
      rcases isBoolean_secMinus i hB x with h | h <;> linarith
  have h2 : E (secPlus i f) ≤ 1 := by
    simpa [E_const] using E_mono (f := secPlus i f) (g := fun _ : ι → Bool => (1 : ℝ)) fun x => by
      rcases isBoolean_secPlus i hB x with h | h <;> linarith
  rcases le_total 0 (E f) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

private lemma E_Bool_split (i : ι) (g : Bool → (ι → Bool) → ℝ)
    (hg : ∀ b x v, g b (Function.update x i v) = g b x) :
    E (fun x => g (x i) x) = (E (g true) + E (g false)) / 2 := by
  rw [← Compression.E_secS i (fun x => g (x i) x)]
  have h : secS i (fun x => g (x i) x) =
      fun x => (1 / 2 : ℝ) * (g true x + g false x) := by
    funext x
    simp only [secS, Function.update_self, hg]
    ring
  rw [h, E_smul, E_add]
  ring

private lemma E_lift4 {i0 i1 i2 i3 : ι} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (Φ : Bool → Bool → Bool → Bool → ℝ) :
    E (fun x : ι → Bool => Φ (x i0) (x i1) (x i2) (x i3)) =
      (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, Φ b0 b1 b2 b3) / 16 := by
  rw [E_Bool_split i0 (fun b0 x => Φ b0 (x i1) (x i2) (x i3))
    (fun b0 x v => by simp [Function.update_of_ne h01.symm, Function.update_of_ne h02.symm,
      Function.update_of_ne h03.symm])]
  rw [E_Bool_split i1 (fun b1 x => Φ true b1 (x i2) (x i3))
    (fun b1 x v => by simp [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm])]
  rw [E_Bool_split i1 (fun b1 x => Φ false b1 (x i2) (x i3))
    (fun b1 x v => by simp [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm])]
  have h2 (b0 b1 : Bool) :
      E (fun x : ι → Bool => Φ b0 b1 (x i2) (x i3)) =
        ((Φ b0 b1 true true + Φ b0 b1 true false) / 2 +
          (Φ b0 b1 false true + Φ b0 b1 false false) / 2) / 2 := by
    rw [E_Bool_split i2 (fun b2 x => Φ b0 b1 b2 (x i3))
      (fun b2 x v => by simp [Function.update_of_ne h23.symm])]
    rw [E_Bool_split i3 (fun b3 _ => Φ b0 b1 true b3) (fun _ _ _ => rfl)]
    rw [E_Bool_split i3 (fun b3 _ => Φ b0 b1 false b3) (fun _ _ _ => rfl)]
    simp only [E_const]
  rw [h2, h2, h2, h2]
  simp only [Fintype.sum_bool]
  ring

private def Z4 (b0 b1 b2 b3 : Bool) : ℝ := sgn b0 + sgn b1 + sgn b2 + sgn b3

/-- (M) Lemma 9.4 (l. 2293-2295): if an increasing Boolean function `f` of mean `m = E f` has at
least four
active coordinates, then one of them has first-level coefficient `0 < x = f̂({i}) ≤ b(m)`, and its
sections
`f₋, f₊` have means `m - x` and `m + x`. -/
theorem exists_active_coord_le_bcap {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f)
    (hcard : 4 ≤ (activeSet f).card) :
    ∃ i ∈ activeSet f, 0 < fc f {i} ∧ fc f {i} ≤ bcap (E f) ∧
      E (secMinus i f) = E f - fc f {i} ∧ E (secPlus i f) = E f + fc f {i} := by
  have hne0 : (activeSet f).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (activeSet f) (fun i => fc f {i}) hne0
  set s1 := (activeSet f).erase i0
  have hc1 : 3 ≤ s1.card := by rw [Finset.card_erase_of_mem hi0]; omega
  obtain ⟨i1, hi1⟩ := Finset.card_pos.1 (by omega : 0 < s1.card)
  set s2 := s1.erase i1
  have hc2 : 2 ≤ s2.card := by rw [Finset.card_erase_of_mem hi1]; omega
  obtain ⟨i2, hi2⟩ := Finset.card_pos.1 (by omega : 0 < s2.card)
  set s3 := s2.erase i2
  have hc3 : 1 ≤ s3.card := by rw [Finset.card_erase_of_mem hi2]; omega
  obtain ⟨i3, hi3⟩ := Finset.card_pos.1 (by omega : 0 < s3.card)
  have ⟨h10, hi1_0⟩ := Finset.mem_erase.1 hi1
  have ⟨h21, hi2_1⟩ := Finset.mem_erase.1 hi2
  have ⟨h20, hi2_0⟩ := Finset.mem_erase.1 hi2_1
  have ⟨h32, hi3_2⟩ := Finset.mem_erase.1 hi3
  have ⟨h31, hi3_1⟩ := Finset.mem_erase.1 hi3_2
  have ⟨h30, hi3_0⟩ := Finset.mem_erase.1 hi3_1
  have hsum_ge : 4 * fc f {i0} ≤ E (fun x => f x * Z4 (x i0) (x i1) (x i2) (x i3)) := by
    have heq : (fun x => f x * Z4 (x i0) (x i1) (x i2) (x i3)) =
        fun x => (f x * chi {i0} x + f x * chi {i1} x) +
          (f x * chi {i2} x + f x * chi {i3} x) := by
      funext x
      simp only [Z4, chi_singleton]
      ring
    rw [heq, E_add, E_add, E_add]
    change 4 * fc f {i0} ≤ (fc f {i0} + fc f {i1}) + (fc f {i2} + fc f {i3})
    linarith [hmin i0 hi0, hmin i1 hi1_0, hmin i2 hi2_0, hmin i3 hi3_0]
  have hpt0 : ∀ x, f x * Z4 (x i0) (x i1) (x i2) (x i3) ≤ |Z4 (x i0) (x i1) (x i2) (x i3)| := by
    intro x
    rcases hB x with h | h <;> rw [h]
    · linarith [le_abs_self (Z4 (x i0) (x i1) (x i2) (x i3))]
    · linarith [neg_le_abs (Z4 (x i0) (x i1) (x i2) (x i3))]
  have hpt1 : ∀ x, f x * Z4 (x i0) (x i1) (x i2) (x i3) ≤
      2 * f x + |Z4 (x i0) (x i1) (x i2) (x i3) - 2| := by
    intro x
    rcases hB x with h | h <;> rw [h]
    · linarith [le_abs_self (Z4 (x i0) (x i1) (x i2) (x i3) - 2)]
    · linarith [neg_le_abs (Z4 (x i0) (x i1) (x i2) (x i3) - 2)]
  have hpt2 : ∀ x, f x * Z4 (x i0) (x i1) (x i2) (x i3) ≤
      (-2 : ℝ) * f x + |Z4 (x i0) (x i1) (x i2) (x i3) + 2| := by
    intro x
    rcases hB x with h | h <;> rw [h]
    · linarith [le_abs_self (Z4 (x i0) (x i1) (x i2) (x i3) + 2)]
    · linarith [neg_le_abs (Z4 (x i0) (x i1) (x i2) (x i3) + 2)]
  have hE0 : E (fun x : ι → Bool => |Z4 (x i0) (x i1) (x i2) (x i3)|) = 3 / 2 := by
    rw [E_lift4 h10.symm h20.symm h30.symm h21.symm h31.symm h32.symm
      (fun b0 b1 b2 b3 => |Z4 b0 b1 b2 b3|)]
    norm_num [Fintype.sum_bool, Z4, sgn]
  have hE1 : E (fun x : ι → Bool => |Z4 (x i0) (x i1) (x i2) (x i3) - 2|) = 9 / 4 := by
    rw [E_lift4 h10.symm h20.symm h30.symm h21.symm h31.symm h32.symm
      (fun b0 b1 b2 b3 => |Z4 b0 b1 b2 b3 - 2|)]
    norm_num [Fintype.sum_bool, Z4, sgn]
  have hE2 : E (fun x : ι → Bool => |Z4 (x i0) (x i1) (x i2) (x i3) + 2|) = 9 / 4 := by
    rw [E_lift4 h10.symm h20.symm h30.symm h21.symm h31.symm h32.symm
      (fun b0 b1 b2 b3 => |Z4 b0 b1 b2 b3 + 2|)]
    norm_num [Fintype.sum_bool, Z4, sgn]
  have hb0 : fc f {i0} ≤ 3 / 8 := by
    have := hsum_ge.trans (E_mono hpt0)
    linarith
  have hb1 : fc f {i0} ≤ 9 / 16 - |E f| / 2 := by
    have hm1 := hsum_ge.trans (E_mono hpt1)
    have hm2 := hsum_ge.trans (E_mono hpt2)
    rw [E_add, E_smul, hE1] at hm1
    rw [E_add, E_smul, hE2] at hm2
    rcases le_total 0 (E f) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have hi0_act : IsActive f i0 := by
    classical exact (Finset.mem_filter.1 hi0).2
  refine ⟨i0, hi0, (isActive_iff_fc_pos hmono i0).1 hi0_act, ?_, E_secMinus_and_secPlus i0 f⟩
  unfold bcap
  exact le_min (le_min hb0 hb1) (fc_le_one_sub_abs i0 hB)

end QStab.Sec9
