/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Continuum zero decay finite nets -/

@[expose] public section

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local notation "mesh[" b "," k "]" => ((2 : ℝ) ^ (3 * k + 1) * b ^ 3)⁻¹

private theorem inward_rounding_bounds (h t s : ℝ) (hh : 0 < h) :
    let t' := (⌈t / h⌉ : ℝ) * h
    let s' := (⌊s / h⌋ : ℝ) * h
    t ≤ t' ∧ t' < t + h ∧ s - h < s' ∧ s' ≤ s ∧
      s - t - 2 * h < s' - t' ∧ s' - t' ≤ s - t := by
  dsimp only
  -- Multiply the ceiling and floor bounds by the common positive mesh.
  have ht₁ := (div_le_iff₀ hh).mp (Int.le_ceil (t / h))
  have ht₂ : (⌈t / h⌉ : ℝ) * h < t + h := by
    have hmul := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (t / h)) hh
    rwa [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hmul
  have hs₁ : s - h < (⌊s / h⌋ : ℝ) * h := by
    have hmul := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor (s / h)) hh
    rwa [sub_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hmul
  have hs₂ := (le_div_iff₀ hh).mp (Int.floor_le (s / h))
  exact ⟨ht₁, ht₂, hs₁, hs₂, by linarith only [ht₂, hs₁], by linarith only [ht₁, hs₂]⟩

/-- The ceiling and floor construction used to realize the approximant whose
existence and inequalities are stated in DOV `P:zero-decay`, lines 2850–2854.
This Lean helper supplies the common-mesh rounding details and the loss of
less than two mesh widths of duration. -/
theorem zeroDecay_inward_rounding (h t s : ℝ) (hh : 0 < h) :
    ∃ a c : ℤ, let t' := (a : ℝ) * h
      let s' := (c : ℝ) * h
      t ≤ t' ∧ t' < t + h ∧ s - h < s' ∧ s' ≤ s ∧
        s - t - 2 * h < s' - t' ∧ s' - t' ≤ s - t :=
  ⟨⌈t / h⌉, ⌊s / h⌋, inward_rounding_bounds h t s hh⟩

private noncomputable def spatialNumerator (h x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊x / h⌋ else -⌊(-x) / h⌋

private theorem spatial_rounding_bounds (h x : ℝ) (hh : 0 < h) :
    |(spatialNumerator h x : ℝ) * h| ≤ |x| ∧
      |(spatialNumerator h x : ℝ) * h - x| < h := by
  -- Take the floor of the magnitude, then restore the sign.
  have hfloor (y : ℝ) (hy : 0 ≤ y) :
      |(⌊y / h⌋ : ℝ) * h| ≤ y ∧ |(⌊y / h⌋ : ℝ) * h - y| < h := by
    have hnonneg : (0 : ℝ) ≤ (⌊y / h⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hy hh.le)
    have hlo := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor (y / h)) hh
    rw [sub_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hlo
    have hhi := (le_div_iff₀ hh).mp (Int.floor_le (y / h))
    exact ⟨by rwa [abs_of_nonneg (mul_nonneg hnonneg hh.le)],
      abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hhi, hh]⟩⟩
  by_cases hx : 0 ≤ x
  · simpa only [spatialNumerator, ite_eq_left hx, abs_of_nonneg hx] using hfloor x hx
  · have hx' := neg_nonneg.mpr (le_of_not_ge hx)
    obtain ⟨hmag, herr⟩ := hfloor (-x) hx'
    have hsign : -(⌊(-x) / h⌋ : ℝ) * h - x = -((⌊(-x) / h⌋ : ℝ) * h - -x) := by ring
    refine ⟨?_, ?_⟩
    · simpa only [spatialNumerator, ite_eq_right hx, Int.cast_neg, neg_mul, abs_neg,
        abs_of_nonpos (le_of_not_ge hx)] using hmag
    · simpa only [spatialNumerator, ite_eq_right hx, Int.cast_neg, hsign, abs_neg] using herr

/-- A spatial coordinate can be rounded toward zero within one mesh width,
as required for the box in DOV `P:zero-decay`. -/
theorem zeroDecay_spatial_rounding (h x : ℝ) (hh : 0 < h) :
    ∃ a : ℤ, |(a : ℝ) * h| ≤ |x| ∧ |(a : ℝ) * h - x| < h :=
  ⟨spatialNumerator h x, spatial_rounding_bounds h x hh⟩

/-- Lean's ceiling and floor construction preserves an endpoint already on
the mesh; this exact grid coincidence supports the approximant in DOV
`P:zero-decay`, lines 2850–2854. -/
theorem zeroDecay_grid_coincidence (h : ℝ) (hh : 0 < h) (a : ℤ) :
    ⌈((a : ℝ) * h) / h⌉ = a ∧ ⌊((a : ℝ) * h) / h⌋ = a := by
  rw [mul_div_cancel_right₀ _ (ne_of_gt hh)]
  simp

/-- If four mesh widths fit in the original duration, inward rounding
retains at least half that duration (DOV `P:zero-decay`). -/
theorem zeroDecay_inward_duration (h t s : ℝ) (hh : 0 < h)
    (hfit : 4 * h ≤ s - t) :
    ∃ a c : ℤ, let t' := (a : ℝ) * h
      let s' := (c : ℝ) * h
      t ≤ t' ∧ t' < t + h ∧ s - h < s' ∧ s' ≤ s ∧
        (s - t) / 2 ≤ s' - t' ∧ s' - t' ≤ s - t := by
  obtain ⟨a, c, ha, hb, hc, hd, he, hf⟩ := zeroDecay_inward_rounding h t s hh
  refine ⟨a, c, ha, hb, hc, hd, ?_, hf⟩
  linarith

/-- The four integer choices encode space, start time and duration for the
corrected net in DOV `P:zero-decay`. -/
def zeroDecayGridPoint (h : ℝ) (M : ℕ) (n : Fin 4 → Fin (2 * M + 1)) : Fin 4 → ℝ :=
  let q : Fin 4 → ℝ := fun i => ((n i).val : ℝ) - M
  ![q 0 * h, q 1 * h, q 2 * h, (q 2 + q 3) * h]

/-- The bounded grid points in the box and duration band for DOV
`P:zero-decay`. -/
noncomputable def zeroDecayGrid (h b lower upper : ℝ) (M : ℕ) : Finset (Fin 4 → ℝ) := by
  classical
  exact (Finset.univ.image (zeroDecayGridPoint h M)).filter fun z =>
    (∀ i, |z i| ≤ b) ∧ lower ≤ z 3 - z 2 ∧ z 3 - z 2 ≤ upper

/-- Four bounded integer choices give the cardinality estimate for the
corrected DOV `P:zero-decay` net. -/
theorem zeroDecayGrid_card_le (h b lower upper : ℝ) (M : ℕ) :
    (zeroDecayGrid h b lower upper M).card ≤ (2 * M + 1) ^ 4 := by
  classical
  calc
    (zeroDecayGrid h b lower upper M).card ≤
        (Finset.univ.image (zeroDecayGridPoint h M)).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin 4 → Fin (2 * M + 1))).card := Finset.card_image_le
    _ = (2 * M + 1) ^ 4 := by simp

private theorem spatialNumerator_grid (h : ℝ) (hh : 0 < h) (a : ℤ) :
    spatialNumerator h ((a : ℝ) * h) = a := by
  unfold spatialNumerator
  split
  · exact (zeroDecay_grid_coincidence h hh a).2
  · rw [← neg_mul, ← Int.cast_neg, (zeroDecay_grid_coincidence h hh (-a)).2, neg_neg]

/-- At positive mesh, the four numerators of a grid point are unique
in DOV `P:zero-decay`. -/
theorem zeroDecayGridPoint_injective {h : ℝ} (hh : 0 < h) (M : ℕ) :
    Function.Injective (zeroDecayGridPoint h M) := by
  intro a c heq
  let p (i : Fin 4) : ℝ := ((a i).val : ℝ) - M
  let q (i : Fin 4) : ℝ := ((c i).val : ℝ) - M
  have hoffset (i : Fin 4) (hi : p i = q i) : a i = c i := by
    apply Fin.ext
    exact_mod_cast (sub_left_inj.mp hi)
  have h₀ : p 0 * h = q 0 * h := congrFun heq 0
  have h₁ : p 1 * h = q 1 * h := congrFun heq 1
  have h₂ : p 2 * h = q 2 * h := congrFun heq 2
  have h₃ : (p 2 + p 3) * h = (q 2 + q 3) * h := congrFun heq 3
  -- The start coordinate identifies its numerator, which is then removed from the end.
  have hstart := mul_right_cancel₀ hh.ne' h₂
  have hend := mul_right_cancel₀ hh.ne' h₃
  funext i
  fin_cases i
  · exact hoffset 0 (mul_right_cancel₀ hh.ne' h₀)
  · exact hoffset 1 (mul_right_cancel₀ hh.ne' h₁)
  · exact hoffset 2 hstart
  · exact hoffset 3 (add_left_cancel (hstart ▸ hend))

/-- The level scale `2⁻ᵏ` for the duration band in DOV `P:zero-decay`. -/
noncomputable def zeroDecayScale (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹

/-- The common absolute bound on the four integer numerators of the
corrected net in DOV `P:zero-decay`. -/
noncomputable def zeroDecayNumeratorBound (b : ℝ) (k : ℕ) : ℕ :=
  ⌈2 * b / mesh[b, k]⌉₊ + 2

private theorem zeroDecayScale_pos (k : ℕ) : 0 < zeroDecayScale k := by
  unfold zeroDecayScale
  positivity

private theorem zeroDecayMesh_pos {b : ℝ} (hb : 0 < b) (k : ℕ) :
    0 < mesh[b, k] := by
  positivity

/-- The finite net `D_k` in the strict-time box in DOV `P:zero-decay`,
with upper duration constant 32. -/
noncomputable def zeroDecayNet (b : ℝ) (k : ℕ) : Finset X :=
  let grid := zeroDecayGrid mesh[b, k] b (zeroDecayScale k) (32 * b * zeroDecayScale k)
    (zeroDecayNumeratorBound b k)
  grid.attach.map
    ⟨fun z : ↥grid => ⟨z.val, by
      have hl := zeroDecayScale_pos k
      have hband : zeroDecayScale k ≤ z.val 3 - z.val 2 := (Finset.mem_filter.mp z.property).2.2.1
      exact sub_pos.mp (hl.trans_le hband)⟩,
      fun _ _ heq => Subtype.ext (congrArg (fun z : X => z.val) heq)⟩

private theorem mem_zeroDecayNet_iff_grid (b : ℝ) (k : ℕ) (z : X) :
    z ∈ zeroDecayNet b k ↔
      z.val ∈ zeroDecayGrid mesh[b, k] b (zeroDecayScale k)
        (32 * b * zeroDecayScale k) (zeroDecayNumeratorBound b k) := by
  unfold zeroDecayNet
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w, _, rfl⟩
    exact w.property
  · intro hz
    exact ⟨⟨z.val, hz⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private theorem encode_numerator {M : ℕ} {a : ℤ} (ha : |a| ≤ (M : ℤ)) :
    ∃ n : Fin (2 * M + 1), (n.val : ℝ) - M = (a : ℝ) := by
  -- Translate the signed interval [-M,M] to [0,2M].
  obtain ⟨hlo, hhi⟩ := abs_le.mp ha
  have hcast : ((a + (M : ℤ)).toNat : ℤ) = a + M := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨(a + (M : ℤ)).toNat, by omega⟩, ?_⟩
  have hreal : ((a + (M : ℤ)).toNat : ℝ) = (a : ℝ) + M := by exact_mod_cast hcast
  exact sub_eq_of_eq_add hreal

private theorem numerator_abs_le {h b : ℝ} (hh : 0 < h) {a : ℤ}
    (ha : |(a : ℝ) * h| ≤ 2 * b) : |a| ≤ (⌈2 * b / h⌉₊ + 2 : ℕ) := by
  -- Remove the common mesh and compare to the ceiling.
  rw [abs_mul, abs_of_pos hh] at ha
  have hle := ((le_div_iff₀ hh).mpr ha).trans (Nat.le_ceil (2 * b / h))
  have hbound : |(a : ℝ)| ≤ ((⌈2 * b / h⌉₊ + 2 : ℕ) : ℝ) := by
    exact hle.trans (by exact_mod_cast Nat.le_add_right ⌈2 * b / h⌉₊ 2)
  exact_mod_cast hbound

/-- Membership in the DOV `P:zero-decay` net is exactly the box constraint,
the duration band with constant 32, and the four mesh numerator conditions. -/
theorem mem_zeroDecayNet {b : ℝ} (hb : 2 ≤ b) (k : ℕ) (z : X) :
    z ∈ zeroDecayNet b k ↔
      (∀ i, |z.val i| ≤ b) ∧
      zeroDecayScale k ≤ z.val 3 - z.val 2 ∧
      z.val 3 - z.val 2 ≤ 32 * b * zeroDecayScale k ∧
      ∃ a c e f : ℤ, z.val =
        ![(a : ℝ) * mesh[b, k], (c : ℝ) * mesh[b, k],
          (e : ℝ) * mesh[b, k], ((e : ℝ) + (f : ℝ)) * mesh[b, k]] := by
  rw [mem_zeroDecayNet_iff_grid]
  classical
  let h := mesh[b, k]
  let M := zeroDecayNumeratorBound b k
  have hb₀ : 0 < b := by linarith only [hb]
  constructor
  · intro hz
    obtain ⟨himg, hbox, hlo, hhi⟩ := Finset.mem_filter.mp hz
    obtain ⟨n, _, hn⟩ := Finset.mem_image.mp himg
    let q (i : Fin 4) : ℤ := ((n i).val : ℤ) - M
    refine ⟨hbox, hlo, hhi, q 0, q 1, q 2, q 3, ?_⟩
    rw [← hn]
    simp only [zeroDecayGridPoint, q, M, Int.cast_sub, Int.cast_natCast]
  · rintro ⟨hbox, hlo, hhi, a, c, e, f, hz⟩
    have hx : z.val 0 = (a : ℝ) * h := congrFun hz 0
    have hy : z.val 1 = (c : ℝ) * h := congrFun hz 1
    have ht : z.val 2 = (e : ℝ) * h := congrFun hz 2
    have hs : z.val 3 = ((e : ℝ) + (f : ℝ)) * h := congrFun hz 3
    have hn₀ : |(a : ℝ) * h| ≤ b := hx ▸ hbox 0
    have hn₁ : |(c : ℝ) * h| ≤ b := hy ▸ hbox 1
    have hn₂ : |(e : ℝ) * h| ≤ b := ht ▸ hbox 2
    have hduration : z.val 3 - z.val 2 = (f : ℝ) * h := by
      rw [hs, ht]
      ring
    have hn₃ : |(f : ℝ) * h| ≤ 2 * b := by
      rw [← hduration]
      have htriangle : |z.val 3 - z.val 2| ≤ |z.val 3| + |z.val 2| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (z.val 3) 0 (z.val 2)
      exact htriangle.trans (by linarith only [hbox 3, hbox 2])
    -- Every valid box point has all four numerators in the encoded range.
    have hb₂ : b ≤ 2 * b := by linarith only [hb]
    have hh := zeroDecayMesh_pos hb₀ k
    obtain ⟨n₀, he₀⟩ := encode_numerator (M := M) (numerator_abs_le hh (hn₀.trans hb₂))
    obtain ⟨n₁, he₁⟩ := encode_numerator (M := M) (numerator_abs_le hh (hn₁.trans hb₂))
    obtain ⟨n₂, he₂⟩ := encode_numerator (M := M) (numerator_abs_le hh (hn₂.trans hb₂))
    obtain ⟨n₃, he₃⟩ := encode_numerator (M := M) (numerator_abs_le hh hn₃)
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨![n₀, n₁, n₂, n₃], Finset.mem_univ _, ?_⟩, hbox, hlo, hhi⟩
    change ![((n₀.val : ℝ) - M) * h, ((n₁.val : ℝ) - M) * h, ((n₂.val : ℝ) - M) * h,
      (((n₂.val : ℝ) - M) + ((n₃.val : ℝ) - M)) * h] = z.val
    rw [he₀, he₁, he₂, he₃]
    exact hz.symm

/-- The corrected DOV `P:zero-decay` level net has at most
`9^4 * b^16 * 2^(12*k)` points. -/
theorem zeroDecayNet_card_le {b : ℝ} (hb : 2 ≤ b) (k : ℕ) :
    ((zeroDecayNet b k).card : ℝ) ≤ 9 ^ 4 * b ^ 16 * (2 : ℝ) ^ (12 * k) := by
  let M := zeroDecayNumeratorBound b k
  let S := b ^ 4 * (2 : ℝ) ^ (3 * k)
  have hb₀ : 0 < b := by linarith only [hb]
  have hcount : (zeroDecayNet b k).card ≤ (2 * M + 1) ^ 4 := by
    simpa only [zeroDecayNet, Finset.card_map, Finset.card_attach] using
      zeroDecayGrid_card_le mesh[b, k] b (zeroDecayScale k)
        (32 * b * zeroDecayScale k) M
  -- The ceiling argument is exactly four times the width and level factor.
  have harg : 2 * b / mesh[b, k] = 4 * S := by
    rw [div_inv_eq_mul, pow_succ]
    dsimp only [S]
    ring
  have hS : 16 ≤ S := by
    calc
      (16 : ℝ) = 2 ^ 4 * 1 := by norm_num
      _ ≤ S := mul_le_mul (pow_le_pow_left₀ (by norm_num) hb 4)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) zero_le_one (by positivity)
  have hM : (M : ℝ) < 4 * S + 3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * b / mesh[b, k] by
      exact div_nonneg (by positivity) (zeroDecayMesh_pos hb₀ k).le)
    rw [harg] at hc
    simp only [M, zeroDecayNumeratorBound, Nat.cast_add, Nat.cast_ofNat, harg]
    linarith only [hc]
  have hsize : 2 * (M : ℝ) + 1 ≤ 9 * S := by linarith only [hM, hS]
  calc
    ((zeroDecayNet b k).card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ 4 := by exact_mod_cast hcount
    _ ≤ (9 * S) ^ 4 := pow_le_pow_left₀ (by positivity) hsize 4
    _ = 9 ^ 4 * b ^ 16 * (2 : ℝ) ^ (12 * k) := by
      simp only [S, mul_pow, ← pow_mul]
      rw [show 3 * k * 4 = 12 * k by omega]
      ring

/-- The DOV `P:zero-decay` mesh is half the cube of the ratio of the
level scale to the box width. -/
theorem zeroDecayMesh_eq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    mesh[b, k] = (zeroDecayScale k / b) ^ 3 / 2 := by
  rw [zeroDecayScale, pow_succ, show 3 * k = k * 3 by omega,
    pow_mul, div_pow, inv_pow]
  field_simp [hb.ne']

private theorem exists_zeroDecay_level {b d : ℝ} (hb : 2 ≤ b) (hd : 0 < d) (hbox : d ≤ 2 * b) :
    ∃ k : ℕ, 1 ≤ k ∧ zeroDecayScale k ≤ min d 1 / 4 ∧
      min d 1 / 4 < 2 * zeroDecayScale k ∧ d ≤ 32 * b * zeroDecayScale k := by
  by_cases hdlarge : 1 ≤ d
  · -- Above duration one, take the level for the clipped duration one.
    refine ⟨2, by decide, ?_, ?_, ?_⟩
    · norm_num [min_eq_right hdlarge, zeroDecayScale]
    · norm_num [min_eq_right hdlarge, zeroDecayScale]
    · norm_num [zeroDecayScale]
      linarith only [hb, hbox]
  · -- Otherwise take the first dyadic scale at or below d/4.
    have hdsmall : d ≤ 1 := (lt_of_not_ge hdlarge).le
    have hex : ∃ k : ℕ, zeroDecayScale k ≤ d / 4 := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < d / 4 by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact ⟨k, by simpa only [zeroDecayScale, inv_pow] using hk.le⟩
    let k := Nat.find hex
    have hk : zeroDecayScale k ≤ d / 4 := Nat.find_spec hex
    have hk₀ : k ≠ 0 := by
      intro h
      rw [h, zeroDecayScale, pow_zero, inv_one] at hk
      linarith only [hk, hdsmall]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
    have hprev : d / 4 < zeroDecayScale j :=
      lt_of_not_ge (Nat.find_min hex (show j < k by omega))
    have hscale : zeroDecayScale j = 2 * zeroDecayScale k := by
      rw [hj, zeroDecayScale, zeroDecayScale, pow_succ]
      field_simp
    rw [hscale] at hprev
    refine ⟨k, by omega, ?_, ?_, ?_⟩
    · rwa [min_eq_left hdsmall]
    · rwa [min_eq_left hdsmall]
    · calc
        d ≤ 8 * zeroDecayScale k := by linarith only [hprev]
        _ ≤ 32 * b * zeroDecayScale k :=
          mul_le_mul_of_nonneg_right (by linarith only [hb]) (zeroDecayScale_pos k).le

private theorem inward_time_box {b t s t' s' : ℝ}
    (ht : |t| ≤ b) (hs : |s| ≤ b) (ht' : t ≤ t') (hs' : s' ≤ s) (hord : t' ≤ s') :
    |t'| ≤ b ∧ |s'| ≤ b := by
  -- The two rounded endpoints remain in the original time interval.
  have htlo := (abs_le.mp ht).1.trans ht'
  have hshi := hs'.trans (abs_le.mp hs).2
  exact ⟨abs_le.mpr ⟨htlo, hord.trans hshi⟩, abs_le.mpr ⟨htlo.trans hord, hshi⟩⟩

private theorem approximation_at_level {b : ℝ} (hb : 2 ≤ b) (k : ℕ) (v : X)
    (hv : ∀ i, |v.val i| ≤ b) (hlo : zeroDecayScale k ≤ min (v.val 3 - v.val 2) 1 / 4)
    (hhi : v.val 3 - v.val 2 ≤ 32 * b * zeroDecayScale k) :
    ∃ u ∈ zeroDecayNet b k,
      (v.val 3 - v.val 2) / 2 ≤ u.val 3 - u.val 2 ∧ u.val 3 - u.val 2 ≤ v.val 3 - v.val 2 ∧
      ‖u.val - v.val‖ ≤ mesh[b, k] ∧
      mesh[b, k] ≤ (min (v.val 3 - v.val 2) 1 / (4 * b)) ^ 3 ∧
      b * ‖u.val - v.val‖ ^ (1 / 3 : ℝ) ≤ min (min (v.val 3 - v.val 2) (u.val 3 - u.val 2)) 1 / 2 ∧
      (v ∈ zeroDecayNet b k → u = v) := by
  let d := v.val 3 - v.val 2
  let r := zeroDecayScale k
  let h := mesh[b, k]
  have hb₀ : 0 < b := by linarith only [hb]
  have hh : 0 < h := zeroDecayMesh_pos hb₀ k
  have hr : 0 < r := zeroDecayScale_pos k
  have hd : 0 < d := sub_pos.mpr v.property
  -- The dyadic cutoff leaves at least four mesh widths in the input duration.
  have hmin : 4 * r ≤ min d 1 := by linarith only [hlo]
  obtain ⟨hdr, h1r⟩ := le_min_iff.mp hmin
  have hcube : h ≤ (r / b) ^ 3 := by
    change mesh[b, k] ≤ (zeroDecayScale k / b) ^ 3
    rw [zeroDecayMesh_eq hb₀]
    exact div_le_self (by positivity) (by norm_num)
  have hrb : r / b ≤ r := div_le_self hr.le (by linarith only [hb])
  have hmesh : h ≤ r := by
    calc
      h ≤ (r / b) ^ 3 := hcube
      _ ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hrb 3
      _ ≤ r := by
        have hr1 : r ≤ 1 := by linarith only [h1r]
        calc
          r ^ 3 = r * r * r := by ring
          _ ≤ 1 * 1 * r := mul_le_mul_of_nonneg_right
            (mul_le_mul hr1 hr1 hr.le zero_le_one) hr.le
          _ = r := by simp
  have hfit : 4 * h ≤ d := by linarith only [hmesh, hdr]
  have hmesh_duration : h ≤ (min d 1 / (4 * b)) ^ 3 := by
    apply hcube.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
    rw [div_le_div_iff₀ hb₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hmin hb₀.le).trans_eq' (by ring)
  -- Round space toward zero and the time endpoints inward on the same mesh.
  let a := spatialNumerator h (v.val 0)
  let c := spatialNumerator h (v.val 1)
  let e := ⌈v.val 2 / h⌉
  let f := ⌊v.val 3 / h⌋
  let t := (e : ℝ) * h
  let s := (f : ℝ) * h
  obtain ⟨ht₁, ht₂, hs₁, hs₂, hshort, hlong⟩ := inward_rounding_bounds h (v.val 2) (v.val 3) hh
  have hhalf : d / 2 ≤ s - t := by linarith only [hshort, hfit]
  have horder : t < s := sub_pos.mp (lt_of_lt_of_le (by positivity) hhalf)
  let u : X := ⟨![(a : ℝ) * h, (c : ℝ) * h, t, s], horder⟩
  have huDuration : u.val 3 - u.val 2 = s - t := rfl
  obtain ⟨ha₁, ha₂⟩ := spatial_rounding_bounds h (v.val 0) hh
  obtain ⟨hc₁, hc₂⟩ := spatial_rounding_bounds h (v.val 1) hh
  obtain ⟨htbox, hsbox⟩ := inward_time_box (hv 2) (hv 3) ht₁ hs₂ horder.le
  have ht_error : |t - v.val 2| < h := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht₁)]
    linarith only [ht₂]
  have hs_error : |s - v.val 3| < h := by
    rw [abs_of_nonpos (sub_nonpos.mpr hs₂)]
    linarith only [hs₁]
  -- The duration numerator is the difference of the two endpoint numerators.
  have hu : u ∈ zeroDecayNet b k := (mem_zeroDecayNet hb k u).mpr (by
    refine ⟨?_, ?_, ?_, a, c, e, f - e, ?_⟩
    · intro i
      fin_cases i
      · exact ha₁.trans (hv 0)
      · exact hc₁.trans (hv 1)
      · exact htbox
      · exact hsbox
    · rw [huDuration]
      linarith only [hdr, hhalf, hr]
    · exact hlong.trans hhi
    · have hs_grid : s = ((e : ℝ) + ((f - e : ℤ) : ℝ)) * h := by
        simp only [s, Int.cast_sub]
        ring
      change ![(a : ℝ) * h, (c : ℝ) * h, t, s] =
        ![(a : ℝ) * h, (c : ℝ) * h, t, ((e : ℝ) + ((f - e : ℤ) : ℝ)) * h]
      rw [hs_grid])
  -- In the product sup norm the four coordinate errors cost just one mesh width.
  have herr : ‖u.val - v.val‖ ≤ h := by
    apply (pi_norm_le_iff_of_nonneg hh.le).mpr
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    fin_cases i
    · exact ha₂.le
    · exact hc₂.le
    · exact ht_error.le
    · exact hs_error.le
  have hroot : ‖u.val - v.val‖ ^ (1 / 3 : ℝ) ≤ r / b := by
    calc
      _ ≤ ((r / b) ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (herr.trans hcube) (by norm_num)
      _ = _ := by
        simpa only [Nat.cast_ofNat, one_div] using
          Real.pow_rpow_inv_natCast (n := 3) (show 0 ≤ r / b by positivity) (by decide)
  have hmin_duration : 2 * r ≤ min (min d (s - t)) 1 := by
    exact le_min (le_min (by linarith only [hdr, hr]) (by linarith only [hdr, hhalf]))
      (by linarith only [h1r, hr])
  refine ⟨u, hu, hhalf, hlong, herr, hmesh_duration, ?_, ?_⟩
  · -- The cube root of the mesh, multiplied by b, fits the source comparison.
    calc
      _ ≤ b * (r / b) := mul_le_mul_of_nonneg_left hroot hb₀.le
      _ = r := by rw [mul_comm, div_mul_cancel₀ _ hb₀.ne']
      _ ≤ _ := by
        rw [huDuration]
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa only [mul_comm] using
          hmin_duration)
  · -- On a grid hit each rounding operation returns its original coordinate.
    intro hgrid
    obtain ⟨_, _, _, a₀, c₀, e₀, f₀, hv_grid⟩ := (mem_zeroDecayNet hb k v).mp hgrid
    have hv₀ : v.val 0 = (a₀ : ℝ) * h := congrFun hv_grid 0
    have hv₁ : v.val 1 = (c₀ : ℝ) * h := congrFun hv_grid 1
    have hv₂ : v.val 2 = (e₀ : ℝ) * h := congrFun hv_grid 2
    have hv₃ : v.val 3 = ((e₀ + f₀ : ℤ) : ℝ) * h := by
      rw [Int.cast_add]
      exact congrFun hv_grid 3
    apply Subtype.ext
    funext i
    fin_cases i
    · change (spatialNumerator h (v.val 0) : ℝ) * h = v.val 0
      rw [hv₀, spatialNumerator_grid h hh a₀]
    · change (spatialNumerator h (v.val 1) : ℝ) * h = v.val 1
      rw [hv₁, spatialNumerator_grid h hh c₀]
    · change (⌈v.val 2 / h⌉ : ℝ) * h = v.val 2
      rw [hv₂, (zeroDecay_grid_coincidence h hh e₀).1]
    · change (⌊v.val 3 / h⌋ : ℝ) * h = v.val 3
      rw [hv₃, (zeroDecay_grid_coincidence h hh (e₀ + f₀)).2]

/-- DOV `P:zero-decay`, lines 2850–2854, states the existence of an
approximant with the duration and `E:u1u2` inequalities. Lean supplies the
construction: it chooses a dyadic level from the clipped duration, rounds
the time endpoints inward and space toward zero, and proves exact grid
coincidence. The earlier level choice at line 2845 serves the modulus
argument for a pair already satisfying `E:u1u2`; it is distinct from this
clipped-duration approximation level. The mesh bound in terms of duration
is included for interpolation. -/
theorem zeroDecayNet_approx {b : ℝ} (hb : 2 ≤ b) (v : X) (hv : ∀ i, |v.val i| ≤ b) :
    ∃ k : ℕ, 1 ≤ k ∧ zeroDecayScale k ≤ min (v.val 3 - v.val 2) 1 / 4 ∧
      min (v.val 3 - v.val 2) 1 / 4 < 2 * zeroDecayScale k ∧
      ∃ u ∈ zeroDecayNet b k,
        (v.val 3 - v.val 2) / 2 ≤ u.val 3 - u.val 2 ∧ u.val 3 - u.val 2 ≤ v.val 3 - v.val 2 ∧
        ‖u.val - v.val‖ ≤ mesh[b, k] ∧
        mesh[b, k] ≤ (min (v.val 3 - v.val 2) 1 / (4 * b)) ^ 3 ∧
        b * ‖u.val - v.val‖ ^ (1 / 3 : ℝ) ≤
          min (min (v.val 3 - v.val 2) (u.val 3 - u.val 2)) 1 / 2 ∧
        (v ∈ zeroDecayNet b k → u = v) := by
  have hbox : v.val 3 - v.val 2 ≤ 2 * b := by
    linarith only [(abs_le.mp (hv 3)).2, (abs_le.mp (hv 2)).1]
  obtain ⟨k, hk, hlo, hlt, hhi⟩ := exists_zeroDecay_level hb (sub_pos.mpr v.property) hbox
  exact ⟨k, hk, hlo, hlt, approximation_at_level hb k v hv hlo hhi⟩

end PathLaws.DL
