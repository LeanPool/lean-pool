/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicCompactEdgeTails
import Mathlib.Tactic

/-! # Continuum compact modulus dyadic box -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- A Lean dyadic enlargement for applying `L:levy-est` to the paper's
rectangle T = [-b,b]^3 × [ε,2b] in DOV `P:mod-land`. The record retains the
mesh scales and bounds used to place legal time and duration edges under the
approved compact edge bounds. Coordinates are `(x,y,t,d)`, with duration `d`;
the rounded enlarged rectangle is a formal construction, not paper notation. -/
structure CompactModulusDyadicBox where
  /-- The rounded dyadic spatial and time radius. -/
  H : ℝ
  /-- The rounded dyadic lower duration bound. -/
  d₀ : ℝ
  /-- The dyadic mesh width for start-time and duration edges. -/
  h : ℝ
  /-- The base-two exponent of the enlarged radius. -/
  eH : ℤ
  /-- The base-two exponent of the lower duration bound. -/
  ed : ℤ
  /-- The base-two exponent of the temporal mesh width. -/
  eh : ℤ
  /-- The radius of the original compact box. -/
  b : ℝ
  /-- The lower duration bound of the original compact box. -/
  ε : ℝ
  hb : 2 ≤ b
  hε₀ : 0 < ε
  hε₁ : ε ≤ 1
  hH : b ≤ H ∧ H ≤ 2 * b
  hd₀ : ε / 2 ≤ d₀ ∧ d₀ ≤ ε
  hh : (d₀ / (2 * H)) ^ 3 / 2 ≤ h ∧ h ≤ (d₀ / (2 * H)) ^ 3
  hHpow : H = (2 : ℝ) ^ eH
  hd₀pow : d₀ = (2 : ℝ) ^ ed
  hhpow : h = (2 : ℝ) ^ eh

/-- Mathlib's dyadic bracketing lemma, used to choose exact integer powers of
two for the Lean enlargement in the `L:levy-est` geometry of DOV `P:mod-land`. -/
theorem exists_dyadicScaleBracket {x : ℝ} (hx : 0 < x) :
    ∃ n : ℤ, (2 : ℝ) ^ n ≤ x ∧ x < (2 : ℝ) ^ (n + 1) := by
  obtain ⟨n, hn⟩ := exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2)
  exact ⟨n, hn.1, hn.2⟩

/-- For the paper's T = [-b,b]^3 × [ε,2b] in DOV `P:mod-land`, choose the
dyadic enlargement used for the `L:levy-est` argument. Mathlib's bracketing
gives the exact integer-power scales; the rounded rectangle provides legal
mesh steps under the approved compact edge bounds recorded in
`campaigns/directed-landscape/approvals/2026-12-16-dov-mod-land-box-inclusion.md`. -/
theorem exists_compactModulusDyadicBox (b ε : ℝ) (hb : 2 ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ B : CompactModulusDyadicBox, B.b = b ∧ B.ε = ε := by
  obtain ⟨eH, heH⟩ := exists_dyadicScaleBracket (show 0 < b by linarith)
  let H := (2 : ℝ) ^ (eH + 1)
  have hH : b ≤ H ∧ H ≤ 2 * b := by
    have hpow : (2 : ℝ) ^ (eH + 1) = 2 * (2 : ℝ) ^ eH := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    constructor
    · change b ≤ (2 : ℝ) ^ (eH + 1)
      exact heH.2.le
    · change (2 : ℝ) ^ (eH + 1) ≤ 2 * b
      rw [hpow]
      exact mul_le_mul_of_nonneg_left heH.1 (by norm_num)
  obtain ⟨ed, hed⟩ := exists_dyadicScaleBracket hε₀
  let d₀ := (2 : ℝ) ^ ed
  have hd₀ : ε / 2 ≤ d₀ ∧ d₀ ≤ ε := by
    refine ⟨?_, hed.1⟩
    have hpow : (2 : ℝ) ^ (ed + 1) = 2 * d₀ := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    change ε / 2 ≤ (2 : ℝ) ^ ed
    have hlt : ε < 2 * (2 : ℝ) ^ ed := by simpa [hpow, d₀] using hed.2
    linarith
  have hq : 0 < (d₀ / (2 * H)) ^ 3 := by positivity
  obtain ⟨eh, heh⟩ := exists_dyadicScaleBracket hq
  let h := (2 : ℝ) ^ eh
  have hh : (d₀ / (2 * H)) ^ 3 / 2 ≤ h ∧ h ≤ (d₀ / (2 * H)) ^ 3 := by
    constructor
    · have hpow : (2 : ℝ) ^ (eh + 1) = 2 * h := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        ring
      have hlt := heh.2
      rw [hpow] at hlt
      linarith
    · exact heh.1
  refine ⟨⟨H, d₀, h, eH + 1, ed, eh, b, ε, hb, hε₀, hε₁, hH, hd₀, hh, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The lower corner of the Lean dyadic enlargement of the paper's T in DOV
`P:mod-land`, for the `L:levy-est` geometry. -/
noncomputable def compactModulusBoxOrigin (B : CompactModulusDyadicBox) : Fin 4 → ℝ :=
  ![-B.H, -B.H, -B.H, B.d₀]

/-- The anisotropic base mesh of the Lean enlargement for `L:levy-est` in DOV
`P:mod-land`; the accepted compact edge bounds make its time steps legal. -/
noncomputable def compactModulusBoxMesh (B : CompactModulusDyadicBox) : Fin 4 → ℝ :=
  ![B.H, B.H, B.h, B.h]

/-- The rounded coordinate widths of the Lean enlargement of T for applying
`L:levy-est` in DOV `P:mod-land`. -/
noncomputable def compactModulusBoxWidth (B : CompactModulusDyadicBox) : Fin 4 → ℕ := fun i =>
  if i = 0 ∨ i = 1 then 2 else if i = 2 then ⌈2 * B.H / B.h⌉₊ else ⌈2 * B.b / B.h⌉₊

/-- The closed rounded Lean rectangle containing the paper's T in DOV
`P:mod-land`, used for the `L:levy-est` geometry. Its mesh steps are legal
under the approved compact edge bounds. -/
noncomputable def compactModulusBox (B : CompactModulusDyadicBox) : Set (Fin 4 → ℝ) :=
  {p | ∀ i, compactModulusBoxOrigin B i ≤ p i ∧
    p i ≤ compactModulusBoxOrigin B i + compactModulusBoxWidth B i * compactModulusBoxMesh B i}

/-- The chosen origin and base mesh have exact dyadic representations in the
Lean enlargement of T used for the `L:levy-est` geometry of DOV `P:mod-land`. -/
theorem compactModulusBox_origin_mesh_dyadic (B : CompactModulusDyadicBox) :
    compactModulusBoxOrigin B 0 = -((2 : ℝ) ^ B.eH) ∧
    compactModulusBoxOrigin B 1 = -((2 : ℝ) ^ B.eH) ∧
    compactModulusBoxOrigin B 2 = -((2 : ℝ) ^ B.eH) ∧
    compactModulusBoxOrigin B 3 = (2 : ℝ) ^ B.ed ∧
    compactModulusBoxMesh B 0 = (2 : ℝ) ^ B.eH ∧
    compactModulusBoxMesh B 1 = (2 : ℝ) ^ B.eH ∧
    compactModulusBoxMesh B 2 = (2 : ℝ) ^ B.eh ∧
    compactModulusBoxMesh B 3 = (2 : ℝ) ^ B.eh := by
  simp [compactModulusBoxOrigin, compactModulusBoxMesh, B.hHpow, B.hd₀pow, B.hhpow]

private theorem ceil_mul_lower (a m : ℝ) (hm : 0 < m) :
    a ≤ (⌈a / m⌉₊ : ℝ) * m := by
  have hc := Nat.le_ceil (a / m)
  exact (div_le_iff₀ hm).mp hc

/-- Every point of the duration-coordinate rectangle has both spatial
coordinates bounded by H and duration at least d₀ (DOV `P:mod-land`). -/
theorem compactModulusBox_spatial_duration_bounds
    (B : CompactModulusDyadicBox) {p : Fin 4 → ℝ}
    (hp : p ∈ compactModulusBox B) :
    |p 0| ≤ B.H ∧ |p 1| ≤ B.H ∧ B.d₀ ≤ p 3 := by
  have hmem := hp
  simp only [compactModulusBox, Set.mem_ofPred_eq] at hmem
  have hL0 := hmem 0
  have hL1 := hmem 1
  change -B.H ≤ p 0 ∧ p 0 ≤ -B.H + ((2 : ℕ) : ℝ) * B.H at hL0
  change -B.H ≤ p 1 ∧ p 1 ≤ -B.H + ((2 : ℕ) : ℝ) * B.H at hL1
  simp only [Nat.cast_ofNat] at hL0 hL1
  exact ⟨abs_le.mpr ⟨by linarith [hL0.1], by linarith [hL0.2]⟩,
    abs_le.mpr ⟨by linarith [hL1.1], by linarith [hL1.2]⟩, (hmem 3).1⟩

/-- The target DOV rectangle is contained in the selected box. In the paper's
notation it is read inside K^ε_{3b}, since its end time may reach 3b
(DOV `P:mod-land`, author ruling 2026-12-16). -/
theorem compactModulusBox_contains_target
    (B : CompactModulusDyadicBox) {p : Fin 4 → ℝ}
    (hp₀ : -B.b ≤ p 0) (hp₁ : p 0 ≤ B.b)
    (hp₂ : -B.b ≤ p 1) (hp₃ : p 1 ≤ B.b)
    (hp₄ : -B.b ≤ p 2) (hp₅ : p 2 ≤ B.b)
    (hp₆ : B.ε ≤ p 3) (hp₇ : p 3 ≤ 2 * B.b) : p ∈ compactModulusBox B := by
  have hH : 0 < B.H := by linarith [B.hH.1, B.hb]
  have hd₀ : 0 < B.d₀ := lt_of_lt_of_le (by linarith [B.hε₀]) B.hd₀.1
  have hratio : 0 < (B.d₀ / (2 * B.H)) ^ 3 := by positivity
  have hmesh : 0 < B.h := lt_of_lt_of_le (div_pos hratio (by norm_num)) B.hh.1
  have hwidth2 := ceil_mul_lower (2 * B.H) B.h hmesh
  have hwidth3 := ceil_mul_lower (2 * B.b) B.h hmesh
  intro i
  fin_cases i
  · change -B.H ≤ p 0 ∧ p 0 ≤ -B.H + ((2 : ℕ) : ℝ) * B.H
    simp only [Nat.cast_ofNat]
    constructor <;> linarith [B.hH.1, hp₀, hp₁]
  · change -B.H ≤ p 1 ∧ p 1 ≤ -B.H + ((2 : ℕ) : ℝ) * B.H
    simp only [Nat.cast_ofNat]
    constructor <;> linarith [B.hH.1, hp₂, hp₃]
  · change -B.H ≤ p 2 ∧ p 2 ≤ -B.H + (⌈2 * B.H / B.h⌉₊ : ℝ) * B.h
    constructor
    · linarith [B.hH.1, hp₄]
    · linarith only [hwidth2, B.hH.1, hp₅]
  · change B.d₀ ≤ p 3 ∧ p 3 ≤ B.d₀ + (⌈2 * B.b / B.h⌉₊ : ℝ) * B.h
    constructor
    · exact le_trans B.hd₀.2 hp₆
    · linarith only [hwidth3, hd₀, hp₇]

/-- The selected duration mesh has the explicit lower bound used to split
short time-coordinate displacements (DOV `P:mod-land`). -/
theorem compactModulusBox_mesh_lower (B : CompactModulusDyadicBox) :
    B.ε ^ 3 / (1024 * B.b ^ 3) ≤ B.h := by
  have hb : 0 < B.b := by linarith [B.hb]
  have hH : 0 < B.H := by linarith [B.hH.1, B.hb]
  have hε : 0 < B.ε := B.hε₀
  have hd₀ : 0 < B.d₀ := lt_of_lt_of_le (by linarith [hε]) B.hd₀.1
  have hratio : B.ε / (8 * B.b) ≤ B.d₀ / (2 * B.H) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * B.H)).2
    have hden : 2 * B.H ≤ 4 * B.b := by nlinarith [B.hH.2]
    have hprod : (B.ε / (8 * B.b)) * (2 * B.H) ≤ B.ε / 2 := by
      have := mul_le_mul_of_nonneg_left hden (show 0 ≤ B.ε / (8 * B.b) by positivity)
      have hid : (B.ε / (8 * B.b)) * (4 * B.b) = B.ε / 2 := by
        field_simp [ne_of_gt hb]
        norm_num
      nlinarith [this, hid]
    exact hprod.trans B.hd₀.1
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ B.ε / (8 * B.b)) hratio 3
  have hscale : (B.ε / (8 * B.b)) ^ 3 / 2 = B.ε ^ 3 / (1024 * B.b ^ 3) := by
    field_simp [ne_of_gt hb]
    ring
  rw [← hscale]
  exact le_trans (div_le_div_of_nonneg_right hcube (by norm_num)) B.hh.1

/-- Replacing one coordinate by any value in its closed coordinate interval
keeps a point in the physical rectangle (DOV `P:mod-land`). -/
theorem compactModulusBox_coordinate_update (B : CompactModulusDyadicBox)
    {p : Fin 4 → ℝ} (hp : p ∈ compactModulusBox B) (i : Fin 4) (v : ℝ)
    (hv : compactModulusBoxOrigin B i ≤ v ∧
      v ≤ compactModulusBoxOrigin B i + compactModulusBoxWidth B i * compactModulusBoxMesh B i) :
    Function.update p i v ∈ compactModulusBox B := by
  classical
  intro j
  by_cases hij : j = i
  · subst j
    simpa [Function.update] using hv
  · simpa [Function.update, hij] using hp j

/-- A duration-chart time displacement at the DOV `P:mod-land` scale can be
split into 4096 equal steps, each no larger than the selected mesh. -/
theorem compactModulusBox_time_substep_le_mesh (B : CompactModulusDyadicBox)
    {δ : ℝ} (hδ : |δ| ≤ 2 * B.ε ^ 3 / B.b ^ 3) :
    |δ| / 4096 ≤ B.h := by
  have hb : 0 < B.b := by linarith [B.hb]
  have hscale : 0 ≤ B.ε ^ 3 / B.b ^ 3 :=
    div_nonneg (pow_nonneg B.hε₀.le _) (pow_nonneg hb.le _)
  have hsmall : |δ| / 4096 ≤ B.ε ^ 3 / (1024 * B.b ^ 3) := by
    have hscaled := mul_le_mul_of_nonneg_right hδ (by norm_num : (0 : ℝ) ≤ 1 / 4096)
    have hfactor : (2 : ℝ) / 4096 ≤ 1 / 1024 := by norm_num
    have hratio : (2 * B.ε ^ 3 / B.b ^ 3) / 4096 ≤
        B.ε ^ 3 / (1024 * B.b ^ 3) := by
      rw [show (2 * B.ε ^ 3 / B.b ^ 3) / 4096 =
        ((2 : ℝ) / 4096) * (B.ε ^ 3 / B.b ^ 3) by ring,
        show B.ε ^ 3 / (1024 * B.b ^ 3) =
          (1 / 1024 : ℝ) * (B.ε ^ 3 / B.b ^ 3) by ring]
      exact mul_le_mul_of_nonneg_right hfactor hscale
    have hscaled' : |δ| / 4096 ≤ (2 * B.ε ^ 3 / B.b ^ 3) / 4096 := by nlinarith [hscaled]
    exact hscaled'.trans hratio
  exact hsmall.trans (compactModulusBox_mesh_lower B)

/-- A spatial displacement of at most 2b splits into two increments each
bounded by H, as required for the spatial edges (DOV `P:mod-land`). -/
theorem compactModulusBox_spatial_half_le_H (B : CompactModulusDyadicBox)
    {δ : ℝ} (hδ : |δ| ≤ 2 * B.b) : |δ| / 2 ≤ B.H := by
  have h := mul_le_mul_of_nonneg_right hδ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hbH : B.b ≤ B.H := B.hH.1
  nlinarith

/-- Dividing a difference of two level-k dyadic coordinates into 4096 equal
pieces leaves every subdivision point on the refined level k+12 grid
(DOV `P:mod-land`). -/
theorem dyadic_coordinate_subdivision_4096 (k : ℤ) (t δ : ℝ) (a d : ℤ)
    (ht : (2 : ℝ) ^ k * t = a) (hδ : (2 : ℝ) ^ k * δ = d)
    (j : Fin 4097) :
    ∃ z : ℤ, (2 : ℝ) ^ (k + 12) * (t + (j.val : ℝ) * (δ / 4096)) = z := by
  let z : ℤ := 4096 * a + (j.val : ℤ) * d
  have hpow : (2 : ℝ) ^ (k + 12) = (2 : ℝ) ^ k * 4096 := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  refine ⟨z, ?_⟩
  rw [hpow]
  calc
    (2 : ℝ) ^ k * 4096 * (t + (j.val : ℝ) * (δ / 4096)) =
        4096 * ((2 : ℝ) ^ k * t) + (j.val : ℝ) * ((2 : ℝ) ^ k * δ) := by ring
    _ = (z : ℝ) := by
      rw [ht, hδ]
      dsimp [z]
      push_cast
      ring

/-- Linear interpolation between two rectangle durations stays positive,
which keeps every duration-chart subdivision in the strict-time carrier
(DOV `P:mod-land`). -/
theorem compactModulusBox_duration_interpolation_positive (B : CompactModulusDyadicBox)
    {d₁ d₂ : ℝ} (hd₁ : B.d₀ ≤ d₁) (hd₂ : B.d₀ ≤ d₂) (w : ℝ)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    0 < (1 - w) * d₁ + w * d₂ := by
  have h₀ : 0 ≤ 1 - w := by linarith
  have hd₀ : 0 < B.d₀ := lt_of_lt_of_le (by linarith [B.hε₀]) B.hd₀.1
  have hconv : (1 - w) * B.d₀ + w * B.d₀ ≤ (1 - w) * d₁ + w * d₂ :=
    add_le_add (mul_le_mul_of_nonneg_left hd₁ h₀) (mul_le_mul_of_nonneg_left hd₂ hw₀)
  nlinarith

/-- DOV `P:mod-land`: the four coordinate widths have a universal covering
multiplier of order b⁸ ε⁻⁶, so the source's larger b¹⁰ factor also applies. -/
theorem compactModulusBox_cover_multiplier (B : CompactModulusDyadicBox) :
    (∏ i : Fin 4, (compactModulusBoxWidth B i + 1 : ℕ)) ≤
      9 * 4097 ^ 2 * B.b ^ 8 * B.ε⁻¹ ^ 6 := by
  have hb : 0 < B.b := by linarith [B.hb]
  have hH : 0 < B.H := by linarith [B.hH.1, B.hb]
  have hε : 0 < B.ε := B.hε₀
  have hd₀ : 0 < B.d₀ := lt_of_lt_of_le (by linarith [hε]) B.hd₀.1
  have hh : 0 < B.h := by
    have hq : 0 < (B.d₀ / (2 * B.H)) ^ 3 := by positivity
    exact lt_of_lt_of_le (div_pos hq (by norm_num)) B.hh.1
  have hmesh := compactModulusBox_mesh_lower B
  have hInv : B.h⁻¹ ≤ 1024 * B.b ^ 3 * B.ε⁻¹ ^ 3 := by
    apply (inv_le_iff_one_le_mul₀ hh).2
    have hK : 0 ≤ 1024 * B.b ^ 3 * B.ε⁻¹ ^ 3 := by positivity
    calc
      1 = (B.ε ^ 3 / (1024 * B.b ^ 3)) * (1024 * B.b ^ 3 * B.ε⁻¹ ^ 3) := by
        field_simp [ne_of_gt hb, ne_of_gt hε]
      _ = (1024 * B.b ^ 3 * B.ε⁻¹ ^ 3) * (B.ε ^ 3 / (1024 * B.b ^ 3)) := by ring
      _ ≤ (1024 * B.b ^ 3 * B.ε⁻¹ ^ 3) * B.h := mul_le_mul_of_nonneg_left hmesh hK
  have hbase : 2 ≤ B.b ^ 4 * B.ε⁻¹ ^ 3 := by
    have hb1 : 1 ≤ B.b := by linarith [B.hb]
    have hb4 : 16 ≤ B.b ^ 4 := by
      calc
        16 = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ B.b ^ 4 := pow_le_pow_left₀ (by norm_num) B.hb 4
    have heInv : 1 ≤ B.ε⁻¹ := (one_le_inv₀ hε).2 B.hε₁
    have he3 : 1 ≤ B.ε⁻¹ ^ 3 := one_le_pow₀ heInv
    calc
      (2 : ℝ) ≤ B.b ^ 4 := by linarith
      _ ≤ B.b ^ 4 * B.ε⁻¹ ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left he3 (by positivity : 0
        ≤ B.b ^ 4)]
  have hwidthH : (⌈2 * B.H / B.h⌉₊ : ℝ) + 1 ≤ 4097 * B.b ^ 4 * B.ε⁻¹ ^ 3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * B.H / B.h by positivity)
    have hcR : (⌈2 * B.H / B.h⌉₊ : ℝ) < 2 * B.H / B.h + 1 := by exact_mod_cast hc
    have hratio : 2 * B.H / B.h ≤ 4 * B.b * B.h⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by nlinarith [B.hH.2]) (inv_nonneg.mpr hh.le)
    have hprod : 4 * B.b * B.h⁻¹ ≤ 4096 * B.b ^ 4 * B.ε⁻¹ ^ 3 := by
      have hp := mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ 4 * B.b)
      nlinarith [hp]
    nlinarith [hcR, hratio, hprod, hbase]
  have hwidthb : (⌈2 * B.b / B.h⌉₊ : ℝ) + 1 ≤ 4097 * B.b ^ 4 * B.ε⁻¹ ^ 3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * B.b / B.h by positivity)
    have hcR : (⌈2 * B.b / B.h⌉₊ : ℝ) < 2 * B.b / B.h + 1 := by exact_mod_cast hc
    have hratio : 2 * B.b / B.h ≤ 4 * B.b * B.h⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hb]) (inv_nonneg.mpr hh.le)
    have hprod : 4 * B.b * B.h⁻¹ ≤ 4096 * B.b ^ 4 * B.ε⁻¹ ^ 3 := by
      have hp := mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ 4 * B.b)
      nlinarith [hp]
    nlinarith [hcR, hratio, hprod, hbase]
  rw [Fin.prod_univ_four]
  change ((9 * (⌈2 * B.H / B.h⌉₊ + 1) * (⌈2 * B.b / B.h⌉₊ + 1) : ℕ) : ℝ) ≤ _
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, inv_pow]
  have hwidthH' : (⌈2 * B.H / B.h⌉₊ : ℝ) + 1 ≤ 4097 * B.b ^ 4 * B.ε⁻¹ ^ 3 := hwidthH
  have hwidthb' : (⌈2 * B.b / B.h⌉₊ : ℝ) + 1 ≤ 4097 * B.b ^ 4 * B.ε⁻¹ ^ 3 := hwidthb
  calc
    9 * ((⌈2 * B.H / B.h⌉₊ : ℝ) + 1) * ((⌈2 * B.b / B.h⌉₊ : ℝ) + 1) =
        3 * 3 * ((⌈2 * B.H / B.h⌉₊ : ℝ) + 1) * ((⌈2 * B.b / B.h⌉₊ : ℝ) + 1) := by norm_num
    _ ≤
        9 * (4097 * B.b ^ 4 * B.ε⁻¹ ^ 3) * (4097 * B.b ^ 4 * B.ε⁻¹ ^ 3) := by
      have hprod := mul_le_mul hwidthH' hwidthb' (by positivity) (by positivity)
      nlinarith
    _ = 9 * 4097 ^ 2 * B.b ^ 8 * (B.ε ^ 6)⁻¹ := by
      rw [← inv_pow]
      ring

/-- The endpoint-time distance in the duration chart, used for the accepted
`dyadic_compact_coordinate_tails` edge hypotheses (DOV `P:mod-land`). -/
def compactModulusChartTau (p q : Fin 4 → ℝ) : ℝ :=
  max |p 2 - q 2| |(p 2 + p 3) - (q 2 + q 3)|

/-- Changing only the chart time coordinate identifies τ with its increment,
as in `duration_chart_time_edge`. -/
theorem compactModulusChartTau_time (p q : Fin 4 → ℝ) (hd : p 3 = q 3) :
    compactModulusChartTau p q = |p 2 - q 2| := by
  unfold compactModulusChartTau
  exact duration_chart_time_edge (p 2) (p 3) (q 2) (q 3) hd

/-- Changing only the chart duration coordinate identifies τ with its
increment, as in `duration_chart_duration_edge`. -/
theorem compactModulusChartTau_duration (p q : Fin 4 → ℝ) (ht : p 2 = q 2) :
    compactModulusChartTau p q = |p 3 - q 3| := by
  unfold compactModulusChartTau
  exact duration_chart_duration_edge (p 2) (p 3) (q 2) (q 3) ht

/-- A time-coordinate base step supplies exactly the geometric hypotheses of
the second conjunct of `dyadic_compact_coordinate_tails` with `b := B.H` and
`ε := B.d₀`: `2 ≤ H`, both spatial bounds, both duration lower bounds, and the
τ cutoff. The duration-chart identity identifies this τ with the time step.
This is the edge placement from DOV `P:mod-land`, under the author ruling in
`campaigns/directed-landscape/approvals/2026-12-16-dov-mod-land-box-inclusion.md`. -/
theorem compactModulusBox_time_edge_parameters (B : CompactModulusDyadicBox)
    {p q : Fin 4 → ℝ} (hp : p ∈ compactModulusBox B) (hq : q ∈ compactModulusBox B)
    (hxy₀ : p 0 = q 0) (hxy₁ : p 1 = q 1) (hd : p 3 = q 3)
    (hstep : |p 2 - q 2| ≤ B.h) :
    2 ≤ B.H ∧ |p 0| ≤ B.H ∧ |p 1| ≤ B.H ∧ p 0 = q 0 ∧ p 1 = q 1 ∧
      |q 0| ≤ B.H ∧ |q 1| ≤ B.H ∧ p 3 = q 3 ∧
      0 < B.d₀ ∧ B.d₀ ≤ p 3 ∧ B.d₀ ≤ q 3 ∧
      compactModulusChartTau p q ≤ (B.d₀ / (2 * B.H)) ^ 3 := by
  have hpBounds := compactModulusBox_spatial_duration_bounds B hp
  have hqBounds := compactModulusBox_spatial_duration_bounds B hq
  have hH : 2 ≤ B.H := le_trans B.hb B.hH.1
  have hd₀ : 0 < B.d₀ := lt_of_lt_of_le (by linarith [B.hε₀]) B.hd₀.1
  have hτ : compactModulusChartTau p q = |p 2 - q 2| := compactModulusChartTau_time p q hd
  refine ⟨hH, hpBounds.1, hpBounds.2.1, hxy₀, hxy₁, hqBounds.1,
    hqBounds.2.1, hd, hd₀, hpBounds.2.2, hqBounds.2.2, ?_⟩
  rw [hτ]
  exact hstep.trans B.hh.2

/-- A duration-coordinate base step supplies exactly the geometric hypotheses
of the second conjunct of `dyadic_compact_coordinate_tails` with `b := B.H`
and `ε := B.d₀`: `2 ≤ H`, both spatial bounds, both duration lower bounds,
and the τ cutoff. The duration-chart identity identifies this τ with the
duration step. This is the edge placement from DOV `P:mod-land`, under the
author ruling in
`campaigns/directed-landscape/approvals/2026-12-16-dov-mod-land-box-inclusion.md`. -/
theorem compactModulusBox_duration_edge_parameters (B : CompactModulusDyadicBox)
    {p q : Fin 4 → ℝ} (hp : p ∈ compactModulusBox B) (hq : q ∈ compactModulusBox B)
    (hxy₀ : p 0 = q 0) (hxy₁ : p 1 = q 1) (ht : p 2 = q 2)
    (hstep : |p 3 - q 3| ≤ B.h) :
    2 ≤ B.H ∧ |p 0| ≤ B.H ∧ |p 1| ≤ B.H ∧ p 0 = q 0 ∧ p 1 = q 1 ∧
      |q 0| ≤ B.H ∧ |q 1| ≤ B.H ∧ p 2 = q 2 ∧
      0 < B.d₀ ∧ B.d₀ ≤ p 3 ∧ B.d₀ ≤ q 3 ∧
      compactModulusChartTau p q ≤ (B.d₀ / (2 * B.H)) ^ 3 := by
  have hpBounds := compactModulusBox_spatial_duration_bounds B hp
  have hqBounds := compactModulusBox_spatial_duration_bounds B hq
  have hH : 2 ≤ B.H := le_trans B.hb B.hH.1
  have hd₀ : 0 < B.d₀ := lt_of_lt_of_le (by linarith [B.hε₀]) B.hd₀.1
  have hτ : compactModulusChartTau p q = |p 3 - q 3| := compactModulusChartTau_duration p q ht
  refine ⟨hH, hpBounds.1, hpBounds.2.1, hxy₀, hxy₁, hqBounds.1,
    hqBounds.2.1, ht, hd₀, hpBounds.2.2, hqBounds.2.2, ?_⟩
  rw [hτ]
  exact hstep.trans B.hh.2

end PathLaws.DL
