/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LangmuirAdsorptionInterface.Basic
public import LeanPool.LangmuirAdsorptionInterface.Evolution

/-! # Langmuir adsorption interface: regimes

Zero width is exactly sharp competitive Langmuir
coverage. Width equal to scale halves the softening
and reads coverage over two plus total load. One
species absent reduces to single-species Langmuir
with coverage and empty share summing to one.
Equal loads cover equally, each half the total.
Large width bounds total coverage by scale times
total load over width. Joint scale-width scaling
leaves every share invariant; affinity-pressure
rescaling leaves the load invariant.
-/

namespace LeanPool.LangmuirAdsorptionInterface

public section

theorem zero_width_sharp {H a b : Rat} (hH : 0 < H)
    (ha : 0 < a) (hb : 0 < b) :
    cover1 H 0 a b = sharp1 a b
      ∧ cover2 H 0 a b = sharp2 a b
      ∧ emptyShare H 0 a b = sharpEmpty a b
      ∧ totalCover H 0 a b = sharpTotal a b
      ∧ soft H 0 = 1 := by
  have _ := ha
  have _ := hb
  unfold cover1 cover2 emptyShare totalCover sharp1
    sharp2 sharpEmpty sharpTotal soft denom
  have hne : H ≠ 0 := by grind
  refine ⟨by grind, by grind, by grind, by grind,
    by grind⟩

theorem width_eq_scale {H a b : Rat} (hH : 0 < H)
    (ha : 0 < a) (hb : 0 < b) :
    soft H H = 1 / 2
      ∧ cover1 H H a b = a / (2 + a + b)
      ∧ cover2 H H a b = b / (2 + a + b)
      ∧ emptyShare H H a b = 2 / (2 + a + b)
      ∧ totalCover H H a b
          = (a + b) / (2 + a + b) := by
  have _ := ha
  have _ := hb
  unfold soft cover1 cover2 emptyShare totalCover
    denom
  have hne : H ≠ 0 := by grind
  refine ⟨by grind, by grind, by grind, by grind,
    by grind⟩

theorem single_species {H sigma a : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a) :
    cover2 H sigma a 0 = 0
      ∧ totalCover H sigma a 0 = cover1 H sigma a 0
      ∧ cover1 H sigma a 0
          + emptyShare H sigma a 0 = 1
      ∧ cover1 H sigma a 0
          = H * a / ((H + sigma) + H * a) := by
  unfold cover1 cover2 emptyShare totalCover denom
  have hd : 0 < H + sigma + H * (a + 0) := by
    have h1 : 0 < H * a := Rat.mul_pos hH ha
    grind
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem equal_loads {H sigma a : Rat} (hH : 0 < H)
    (hs : 0 < sigma) (ha : 0 < a) :
    cover1 H sigma a a = cover2 H sigma a a
      ∧ cover1 H sigma a a
          = totalCover H sigma a a / 2
      ∧ selectivity a a = 1 := by
  have h1 := cover1_eq_cover2_iff hH hs ha ha
  have h2 := total_eq_cover_add hH hs ha ha
  unfold selectivity
  have hne : a ≠ 0 := by grind
  refine ⟨h1.mpr rfl, by grind, by grind⟩

theorem large_width_total_bound
    {H sigma a b : Rat} (hH : 0 < H) (hs : 0 < sigma)
    (ha : 0 < a) (hb : 0 < b) :
    totalCover H sigma a b < H * (a + b) / sigma
      ∧ cover1 H sigma a b < H * a / sigma
      ∧ sigma / (sigma + H * (a + b))
          < emptyShare H sigma a b := by
  unfold totalCover cover1 emptyShare denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_of_pos hd hs]
    have h1 : 0 < H * (a + b) * (H + H * (a + b)) :=
      Rat.mul_pos (Rat.mul_pos hH (by grind)) (by
        have h2 : 0 < H * (a + b) :=
          Rat.mul_pos hH (by grind)
        grind)
    grind
  · rw [div_lt_div_of_pos hd hs]
    have h1 : 0 < H * a * (H + H * (a + b)) :=
      Rat.mul_pos (Rat.mul_pos hH ha) (by
        have h2 : 0 < H * (a + b) :=
          Rat.mul_pos hH (by grind)
        grind)
    grind
  · rw [div_lt_div_of_pos (by
      have h1 : 0 < H * (a + b) :=
        Rat.mul_pos hH (by grind)
      grind) hd]
    have h1 : 0 < H * H * (a + b) :=
      Rat.mul_pos (Rat.mul_pos hH hH) (by grind)
    grind

theorem width_regimes {H a b : Rat} (hH : 0 < H)
    (ha : 0 < a) (hb : 0 < b) :
    (cover1 H 0 a b = sharp1 a b
      ∧ emptyShare H 0 a b = sharpEmpty a b
      ∧ totalCover H 0 a b = sharpTotal a b
      ∧ soft H 0 = 1)
      ∧ (soft H H = 1 / 2
          ∧ cover1 H H a b = a / (2 + a + b)
          ∧ emptyShare H H a b = 2 / (2 + a + b)
          ∧ totalCover H H a b
              = (a + b) / (2 + a + b))
      ∧ (∀ sigma : Rat, 0 < sigma →
          cover2 H sigma a 0 = 0
            ∧ cover1 H sigma a 0
                + emptyShare H sigma a 0 = 1)
      ∧ (∀ sigma : Rat, 0 < sigma →
          totalCover H sigma a b
            < H * (a + b) / sigma) := by
  have h0 := zero_width_sharp hH ha hb
  have hH2 := width_eq_scale hH ha hb
  exact ⟨⟨h0.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2⟩,
    ⟨hH2.1, hH2.2.1, hH2.2.2.2.1, hH2.2.2.2.2⟩,
    fun sigma hs =>
      ⟨(single_species hH hs ha).1,
        (single_species hH hs ha).2.2.1⟩,
    fun sigma hs =>
      (large_width_total_bound hH hs ha hb).1⟩

theorem scale_width_scaling {H sigma a b c : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) :
    cover1 (c * H) (c * sigma) a b
        = cover1 H sigma a b
      ∧ cover2 (c * H) (c * sigma) a b
          = cover2 H sigma a b
      ∧ emptyShare (c * H) (c * sigma) a b
          = emptyShare H sigma a b
      ∧ totalCover (c * H) (c * sigma) a b
          = totalCover H sigma a b
      ∧ soft (c * H) (c * sigma) = soft H sigma := by
  unfold cover1 cover2 emptyShare totalCover soft
    denom
  have hd := denom_pos hH hs ha hb
  unfold denom at hd
  have hne : c ≠ 0 := by grind
  refine ⟨by grind, by grind, by grind, by grind,
    by grind⟩

theorem load_scaling {K P c : Rat} (hc : c ≠ 0) :
    load (c * K) (P / c) = load K P := by
  unfold load
  grind

theorem selectivity_scaling {a b c : Rat}
    (hb : 0 < b) (hc : 0 < c) :
    selectivity (c * a) (c * b) = selectivity a b := by
  unfold selectivity
  have hne : c ≠ 0 := by grind
  have hne2 : b ≠ 0 := by grind
  grind

theorem recWidth_scaling {H L e c : Rat} :
    recWidth (c * H) L e = c * recWidth H L e := by
  unfold recWidth
  grind

theorem scaling_regimes {H sigma a b : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) :
    (∀ c : Rat, 0 < c →
      cover1 (c * H) (c * sigma) a b
          = cover1 H sigma a b
        ∧ emptyShare (c * H) (c * sigma) a b
            = emptyShare H sigma a b
        ∧ totalCover (c * H) (c * sigma) a b
            = totalCover H sigma a b
        ∧ soft (c * H) (c * sigma) = soft H sigma)
      ∧ (∀ K P c : Rat, c ≠ 0 →
          load (c * K) (P / c) = load K P)
      ∧ (∀ c : Rat, 0 < c →
          selectivity (c * a) (c * b)
            = selectivity a b)
      ∧ (∀ L e c : Rat,
          recWidth (c * H) L e
            = c * recWidth H L e) := by
  refine ⟨fun c hc => ?_, fun K P c hc =>
      load_scaling hc,
    fun c hc => selectivity_scaling hb hc,
    fun L e c => recWidth_scaling⟩
  have h := scale_width_scaling hH hs ha hb hc
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
