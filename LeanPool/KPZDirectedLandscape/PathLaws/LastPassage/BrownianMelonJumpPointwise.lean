/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianMarginals
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLongBoundPortmanteau
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonCenteredPassageTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonJumpLocalizationMesh
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonJumpLocalizationDeficit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonJumpOuterBounds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetSourceWindow

/-! # Brownian melon jump pointwise -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace PathLaws.DL
open PathLaws.BrownianBridgeGibbs

-- The reversed forward paths have the product Wiener law, which the Pitman map pushes forward.
section BrownianEnvironment
variable (β : ProbabilityMeasure SheetBrownianEnvironment)
variable (hB : ∀ i : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B i)
  β.toMeasure)
variable (hind : iIndepFun (fun i (B : SheetBrownianEnvironment) => B i) β.toMeasure)
include hB hind in
private theorem sheetBrownianMelon_hasLaw (n : ℕ) :
    HasLaw (sheetBrownianMelon n) (brownianMelonLaw (n + 1)).toMeasure β.toMeasure := by
  let W (i : Fin (n + 1)) (B : SheetBrownianEnvironment) := B (-(i.rev.val : ℤ))
  have hinj : Function.Injective (fun i : Fin (n + 1) => -(i.rev.val : ℤ)) := by
    intro i j h
    exact Fin.rev_injective (Fin.ext (by exact_mod_cast (neg_injective h)))
  have hmap := forward_wiener_rows_map_eq_brownianRowLaw β.toMeasure W
    (fun i => hB (-(i.rev.val : ℤ))) (hind.precomp hinj)
  refine ⟨(continuous_sheetBrownianMelon n).measurable.aemeasurable, ?_⟩
  unfold sheetBrownianMelon
  change β.toMeasure.map (pitmanCanonicalAction ∘ fun B i => forwardIncrementHalfPath 0 (W i B)) = _
  rw [← Measure.map_map continuous_pitmanCanonicalAction.measurable, hmap]
  · rfl
  · exact (continuous_pi fun i => (continuous_forwardIncrementHalfPath 0).comp
      (continuous_apply (-(i.rev.val : ℤ)))).measurable

-- Changing the left endpoint leaves the suffix unchanged.
private theorem melonSeamG_le_auxiliary_passage (a d : ℕ)
    (f : RowProfiles ((a + 1) + d)) (xy uv : TimeInterval) (N : {n : ℝ // 0 < n}) (x y : ℝ)
    (z : Set.Icc xy.val.1 xy.val.2) (w : Set.Icc uv.val.1 uv.val.2)
    (hright : xy.val.2 = uv.val.2) (hseam : z.val = w.val) :
    melonSeamF a d f uv N x w + melonSeamG a d f xy N y z ≤ melonSeamH a d f uv N x y := by
  -- The suffix interval depends only on the seam and the right endpoint.
  have hinterval : xy.rightOfSeam z = uv.rightOfSeam w := Subtype.ext (Prod.ext hseam hright)
  have hG : melonSeamG a d f xy N y z = melonSeamG a d f uv N y w := by
    unfold melonSeamG; rw [hinterval, hseam]
  exact hG ▸ melonSeam_triangle a d f uv N x y w

-- The auxiliary source makes the centered prefix equal to sqrt(k*x)/a.
private theorem melon_jump_auxiliary_prefix_center {k x a : ℝ}
    (hk : 0 < k) (hx : 0 < x) (ha : 0 < a) :
    2 * Real.sqrt (2 * k * (x / (2 * a ^ 2))) + 2 * (x / (2 * a ^ 2)) * (-a * Real.sqrt (k / x)) =
        Real.sqrt (k * x) / a := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hxs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hinside : 2 * k * (x / (2 * a ^ 2)) = k * x / a ^ 2 := by
    field_simp
  have haux : Real.sqrt (2 * k * (x / (2 * a ^ 2))) = Real.sqrt k * Real.sqrt x / a := by
    rw [hinside, Real.sqrt_div (mul_nonneg hk.le hx.le), Real.sqrt_mul hk.le, Real.sqrt_sq_eq_abs,
      abs_of_pos ha]
  rw [haux, Real.sqrt_div hk.le, Real.sqrt_mul hk.le]
  field_simp
  nlinarith only [hxs]

private abbrev size (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
private noncomputable abbrev start (n : ℕ) := airySheetPhysicalStart (size n)
private noncomputable abbrev finish (n : ℕ) := rescaledMelonTime (size n)
private noncomputable abbrev rows (n : ℕ) (B : SheetBrownianEnvironment) :=
  sheetMelonRows (sheetBrownianMelon n B)
private noncomputable abbrev rankScale (j : ℕ) := Real.sqrt ((j : ℝ) + 1)
private theorem rankScale_tendsto : Tendsto rankScale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

private theorem tsum_ne_top_of_eventually_le {u v : ℕ → ℝ≥0∞}
    (hu : ∀ j, u j ≠ ∞) (hv : (∑' j, v j) ≠ ∞) (h : ∀ᶠ j in atTop, u j ≤ v j) :
    (∑' j, u j) ≠ ∞ := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp h
  have hs : (∑' j, u (j + J)) ≤ ∑' j, v (j + J) := ENNReal.tsum_le_tsum fun j => hJ _ (by omega)
  have hv' : (∑' j, v (j + J)) ≠ ∞ := by
    apply ne_top_of_le_ne_top hv
    exact ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_right_cancel h) _
  rw [← (ENNReal.summable : Summable (fun j => u (j + J))).sum_add_tsum_nat_add']
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr (fun j _ => hu j), ne_top_of_le_ne_top hv'
    hs⟩
private theorem limsup_add_le_nat (u v : ℕ → ℝ≥0∞) :
    limsup (fun n => u n + v n) atTop ≤ limsup u atTop + limsup v atTop := by
  let U (N : ℕ) := ⨆ n ≥ N, u n
  let V (N : ℕ) := ⨆ n ≥ N, v n
  have hu : Antitone U := fun i j hij => iSup₂_le fun n hn => le_iSup₂ (f := fun n _ => u n) n
    (hij.trans hn)
  have hv : Antitone V := fun i j hij => iSup₂_le fun n hn => le_iSup₂ (f := fun n _ => v n) n
    (hij.trans hn)
  rw [limsup_eq_iInf_iSup_of_nat (u := u), limsup_eq_iInf_iSup_of_nat (u := v)]
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ((tendsto_atTop_iInf hu).add
    (tendsto_atTop_iInf hv))
  intro N
  exact limsup_le_of_le (by isBoundedDefault) ((eventually_ge_atTop N).mono fun n hn =>
    add_le_add (le_iSup₂ (f := fun n _ => u n) n hn) (le_iSup₂ (f := fun n _ => v n) n hn))
private theorem tsum_limsup_le_finite {ι : Type*} [Fintype ι]
    (p : ℕ → ℕ → ℝ≥0∞) (b : ι → ℕ → ℕ → ℝ≥0∞) (hp : ∀ j, limsup (p j) atTop ≠ ∞)
    (hb : ∀ i, (∑' j, limsup (b i j) atTop) ≠ ∞) (h : ∀ᶠ j in atTop, ∀ᶠ n in atTop, p j n ≤ ∑ i,
      b i j n) :
    (∑' j, limsup (p j) atTop) ≠ ∞ := by
  classical
  have hsum (s : Finset ι) (j : ℕ) :
      limsup (fun n => ∑ i ∈ s, b i j n) atTop ≤ ∑ i ∈ s, limsup (b i j) atTop := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (limsup_add_le_nat (b i j) (fun n => ∑ l ∈ s, b l j n)).trans
        (add_le_add_right ih _)
  apply tsum_ne_top_of_eventually_le hp (v := fun j => ∑ i, limsup (b i j) atTop)
  · have he := ENNReal.tsum_comm (f := fun j i => limsup (b i j) atTop)
    rw [show (∑' j, ∑ i, limsup (b i j) atTop) = ∑ i, ∑' j, limsup (b i j) atTop by
      simpa only [tsum_fintype] using he]
    exact ENNReal.sum_ne_top.mpr (fun i _ => hb i)
  · exact h.mono fun j hj => (limsup_le_limsup hj).trans (hsum _ j)
private theorem tsum_limsup_ne_top_bounded (f : ℕ → ℝ≥0∞) (h : ∀ n, f n ≤ 1) :
    limsup f atTop ≠ ∞ :=
  ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
    (limsup_le_of_le (by isBoundedDefault) (.of_forall h))
private def fullBad (x y e : ℝ) (j n : ℕ) : Set SheetBrownianEnvironment :=
  {B | e * rankScale j < |preliminaryAirySheet (rows n B) (x,y)|}

include hB hind in
private theorem fullBad_summable (x y e : ℝ) (hx : 0 ≤ x) (he : 0 < e) :
    (∑' j, limsup (fun n => β.toMeasure (fullBad x y e j n)) atTop) ≠ ∞ := by
  obtain ⟨C₀, C₁, K, d, _, hC₁, hK, hd, htail⟩ :=
    brownian_melon_centered_passage_tail (max x |y|) (hx.trans (le_max_left _ _))
  let a := d * (e / (2 * C₁))
  have ha : 0 < a := by positivity
  -- A polynomial majorant for the stretched exponential is summable.
  apply tsum_ne_top_of_eventually_le (v := fun j => ENNReal.ofReal (K * ((j : ℝ) + 1) ^ (-2 : ℝ)))
  · exact fun j => tsum_limsup_ne_top_bounded _ (fun n => prob_le_one (s := fullBad x y e j n))
  · exact ((by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
      : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-2 : ℝ))).mul_left K).tsum_ofReal_ne_top
  have ht := rankScale_tendsto.const_mul_atTop (show 0 < e / (2 * C₁) by positivity)
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < a / 2 by positivity)
  have hcast : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max 1 (C₀ / C₁)), hcast.eventually hlog] with j hj hjlog
  let t := e / (2 * C₁) * rankScale j
  have ht1 : 1 ≤ t := (le_max_left _ _).trans hj
  have htC : C₀ ≤ C₁ * t := by rw [mul_comm]; exact (div_le_iff₀ hC₁).mp ((le_max_right _ _).trans
    hj)
  have heq : C₁ * t = e * rankScale j / 2 := by dsimp [t]; field_simp
  have hlog0 : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by simp)
  have he' : -a * rankScale j ≤ -2 * Real.log ((j : ℝ) + 1) := by
    rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.sqrt_eq_rpow] at hjlog
    dsimp [rankScale]
    linarith only [hjlog]
  have hpow : t ≤ t ^ ((3 : ℝ) / 2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (1 : ℝ)
      ≤ 3 / 2)
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [htail] with n hn
  have hreal := hn x y hx (le_max_left _ _) (le_max_right _ _) β.toMeasure
    (fun i B => B i) hB hind t (by linarith)
  let E := {B : SheetBrownianEnvironment | C₀ + C₁ * t < |preliminaryAirySheet (rows n B) (x,y)|}
  have hsub : C₀ + C₁ * t ≤ e * rankScale j := by linarith only [htC, heq]
  refine (measure_mono (s := fullBad x y e j n) (t := E) (fun _ h => hsub.trans_lt h)).trans ?_
  rw [← ofReal_measureReal (measure_ne_top β.toMeasure E)]
  apply ENNReal.ofReal_le_ofReal (hreal.trans ?_)
  apply mul_le_mul_of_nonneg_left _ hK.le
  calc
    Real.exp (-d * t ^ ((3 : ℝ) / 2)) ≤ Real.exp (-a * rankScale j) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hpow hd.le
      dsimp [a, t] at *
      linarith only [h]
    _ ≤ Real.exp (-2 * Real.log ((j : ℝ) + 1)) := Real.exp_le_exp.mpr he'
    _ = _ := by rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
private theorem clock_eventually (x z : ℝ) :
    ∀ᶠ n in atTop, start n x < finish n z := by
  simpa only [airySheetPhysicalStart, PNat.val_ofNat, PNat.mk_coe, Nat.cast_add, Nat.cast_one]
    using brownian_melon_prefix_clock_eventually x z
private theorem finish_inverse (n : ℕ) (s : ℝ) :
    finish n (airySheetClockInverse (size n) s) = s := by
  change rescaledMelonTime (size n) _ = s
  unfold rescaledMelonTime airySheetClockInverse
  have h : 0 < ((size n : ℕ+) : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  field_simp
  ring
private theorem rows_zero_order (n : ℕ) (B : SheetBrownianEnvironment) :
    (∀ i, rows n B i 0 = 0) ∧ ∀ s, Monotone (fun i => rows n B i s) := by
  let w (i : Fin (n + 1)) := forwardIncrementHalfPath 0 (sheetBrownianRows n B i.rev)
  have hz (i) : w i 0 = 0 := by simp [w, forwardIncrementHalfPath_apply]
  refine ⟨fun i => ?_, fun s => Fin.monotone_iff_le_succ.mpr fun i => ?_⟩
  · change pitmanCanonicalAction w i.rev (Real.toNNReal 0) = 0
    simpa using pitmanCanonicalAction_zero w hz i.rev
  · have hi : (⟨i.succ.rev.val + 1, by simp only [Fin.val_rev, Fin.val_succ]; omega⟩ :
        Fin (n + 1)) = i.castSucc.rev := Fin.ext (by
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega)
    change pitmanCanonicalAction w i.castSucc.rev s.toNNReal ≤ pitmanCanonicalAction w i.succ.rev
      s.toNNReal
    rw [← hi]
    exact pitmanCanonicalAction_ordered w hz _ _ _
private noncomputable abbrev realSize (n : ℕ) : {s : ℝ // 0 < s} := ⟨(n + 1 : ℝ), by positivity⟩
private noncomputable abbrev win (n : ℕ) (x y : ℝ) (h : start n x ≤ finish n y) :
    TimeInterval := ⟨(start n x, finish n y), h⟩
private theorem seamH_eq (a j : ℕ) (B : SheetBrownianEnvironment) (x y : ℝ)
    (h : start (a + 1 + j) x ≤ finish (a + 1 + j) y) :
    melonSeamH a j (rows (a + 1 + j) B) (win (a + 1 + j) x y h) (realSize (a + 1 + j)) x y =
      preliminaryAirySheet (rows (a + 1 + j) B) (x,y) := by
  rw [preliminaryAirySheet_eq_centered_passage _ _ _ h]
  simp only [melonSeamH, PNat.mk_coe, Nat.cast_add, Nat.cast_one]
private noncomputable def prefixBad (x : ℝ) (hx : 0 < x) (z : ℕ → ℝ)
    (e : ℝ) (j n : ℕ) : Set SheetBrownianEnvironment :=
  if hk : j ≤ n then
    if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) < finish n (z j) then
      {B | e * rankScale j < |brownianMelonPhysicalPrefix n j hk x (z j) hx ht (sheetBrownianMelon n
        B) -
          2 * x * z j - 2 * Real.sqrt (2 * ((j : ℝ) + 1) * x)|}
    else ∅
  else ∅
private theorem seamF_good (a j : ℕ) (B : SheetBrownianEnvironment) (x : ℝ) (hx : 0 < x)
    (z : ℕ → ℝ) (y e : ℝ) (h : start (a + 1 + j) x ≤ finish (a + 1 + j) y)
    (ht : start (a + 1 + j) x < finish (a + 1 + j) (z j))
    (s : Icc (start (a + 1 + j) x) (finish (a + 1 + j) y)) (hs : s.val = finish (a + 1 + j) (z j))
    (hgood : B ∉ prefixBad x hx z e j (a + 1 + j)) :
    |melonSeamF a j (rows (a + 1 + j) B) (win (a + 1 + j) x y h) (realSize (a + 1 + j)) x s -
      2 * x * z j - 2 * Real.sqrt (2 * ((j : ℝ) + 1) * x)| ≤ e * rankScale j := by
  have ht' : 2 * x * (((a + 1 + j : ℕ) : ℝ) + 1) ^ (-(1 / 3 : ℝ)) < finish (a + 1 + j) (z j) := by
    simpa only [airySheetPhysicalStart, PNat.mk_coe, Nat.cast_add, Nat.cast_one] using ht
  rw [prefixBad, dite_eq_left (by omega : j ≤ a + 1 + j), dite_eq_left ht'] at hgood
  have he := brownianMelonPhysicalPrefix_eq_melonSeamF a j x (z j) hx
    (win (a + 1 + j) x y h) s (by simp only [airySheetPhysicalStart, PNat.mk_coe,
      Nat.cast_add, Nat.cast_one]) hs ht' (sheetBrownianMelon _ B)
  simp only [Set.mem_ofPred_eq] at hgood
  have h' := le_of_not_gt hgood
  rw [he] at h'
  exact h'

include hB hind in
private theorem prefixBad_summable (x : ℝ) (hx : 0 < x) (z : ℕ → ℝ) (e : ℝ)
    (h : (∑' k : ℕ+, limsup (fun n : ℕ =>
      if hk : k.val - 1 ≤ n then
        if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) < finish n (z (k.val - 1)) then
          (brownianMelonCenteredPrefixLaw n (k.val - 1) hk x (z (k.val - 1)) hx ht).toMeasure
            {v | e * Real.sqrt k.val < |v - 2 * Real.sqrt (2 * k.val * x)|}
        else 0
      else 0) atTop) ≠ ∞) :
    (∑' j, limsup (fun n => β.toMeasure (prefixBad x hx z e j n)) atTop) ≠ ∞ := by
  rw [← Equiv.pnatEquivNat.symm.tsum_eq] at h
  refine ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun j => limsup_le_limsup (.of_forall fun n
    => ?_))
  simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Nat.succ_eq_add_one,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, prefixBad, rankScale]
  split
  next hk =>
    split
    next ht =>
      rw [brownian_melon_centered_prefix_tail_eq]
      have hlaw := sheetBrownianMelon_hasLaw β hB hind n
      rw [← hlaw.map_eq]
      exact Measure.le_map_apply hlaw.aemeasurable {f | e * rankScale j <
        |brownianMelonPhysicalPrefix n j hk x (z j) hx ht f - 2 * x * z j - 2 * Real.sqrt (2 * (j +
          1) * x)|}
    next => rw [measure_empty]
  next => rw [measure_empty]
private def farSet (a j n : ℕ) (hn : a + 1 + j = n) (x y ε c : ℝ)
    (hg : start n x ≤ finish n y) : Set SheetBrownianEnvironment :=
  let I := win n x y hg
  let f (B) : RowProfiles (a + 1 + j) := fun i => rows n B ⟨i.val, by omega⟩
  {B | ∃ s : Icc (start n x) (finish n y),
    ε * Real.sqrt (j + 1) < |airySheetClockInverse (size n) s + Real.sqrt ((j + 1) / (2 * x))| ∧
    (-c) * Real.sqrt ((j + 1) * x) <
      melonSeamF a j (f B) I (realSize n) x s + melonSeamG a j (f B) I (realSize n) y s}
private noncomputable abbrev farSeam (β : ProbabilityMeasure SheetBrownianEnvironment)
    (x y ε c : ℝ) (j n : ℕ) : ℝ≥0∞ :=
  if hj : j < n then
    if hg : start n x ≤ finish n y then
      β.toMeasure (farSet (n - j - 1) j n (by omega) x y ε c hg)
    else 0
  else 0
private theorem farSeam_eq (β : ProbabilityMeasure SheetBrownianEnvironment)
    (a j : ℕ) (x y ε c : ℝ) (h : start (a + 1 + j) x ≤ finish (a + 1 + j) y) :
    farSeam β x y ε c j (a + 1 + j) = β.toMeasure (farSet a j (a + 1 + j) rfl x y ε c h) := by
  simp only [farSeam, dite_eq_left (by omega : j < a + 1 + j), dite_eq_left h]
  have he (b : ℕ) (hb : b + 1 + j = a + 1 + j) :
      farSet b j (a + 1 + j) hb x y ε c h = farSet a j (a + 1 + j) rfl x y ε c h := by
    obtain rfl : b = a := by omega
    rfl
  rw [he]
private theorem farSeam_le_one (β : ProbabilityMeasure SheetBrownianEnvironment)
    (x y ε c : ℝ) (j n : ℕ) : farSeam β x y ε c j n ≤ 1 := by
  unfold farSeam
  split
  · split
    · exact prob_le_one
    · exact zero_le
  · exact zero_le

private theorem mesh_seam_exclusion {m : ℕ} (q : Fin (m + 1) → ℝ)
    (hq0 : q 0 = 1 / 4) (hq2 : q (Fin.last m) = 2) (hqpos : ∀ i, 0 < q i)
    (a j : ℕ) (B : SheetBrownianEnvironment) (x y ε : ℝ) (hx : 0 < x)
    (η : ℝ) (hη : 0 < η) (hηε : η ≤ ε * Real.sqrt x)
    (hbracket : ∀ b ∈ Icc (1 / 4 : ℝ) 2, ∃ l u, q l ≤ b ∧ b ≤ q u ∧ q u - q l ≤ η ^ 2 / 36)
    (c d : ℝ) (hc4 : c ≤ 1 / 4) (hcη : c = η ^ 2 / 4) (hd : d = c / 4 * Real.sqrt x)
    (hxy : start (a + 1 + j) x < finish (a + 1 + j) y) (h0y : start (a + 1 + j) 0 < finish (a + 1 +
      j) y)
    (hdr : 2 * x * y ≤ d * rankScale j) :
    let n := a + 1 + j
    let v (i : Fin (m + 1)) := x / (2 * q i ^ 2)
    let z (i : Fin (m + 1)) (j : ℕ) := -q i * Real.sqrt (((j : ℝ) + 1) / x)
    ∀ (hv : ∀ i, 0 < v i), (∀ i, z i j ≤ y) →
    (∀ i, start n x < finish n (z i j) ∧ start n (v i) < finish n (z i j)) →
    (∀ i, B ∉ prefixBad x hx (z i) d j n) → (∀ i, B ∉ prefixBad (v i) (hv i) (z i) d j n) →
    B ∉ prefixBad x hx (fun _ => y) d j n → (∀ i, B ∉ fullBad (v i) y d j n) →
    B ∉ fullBad 0 y d j n → B ∉ farSet a j n rfl x y ε c hxy.le := by
  intro n v z hv hj hclock hgoodF hgoodV hgoodY hgoodH hgood0
  rintro ⟨s, hfar, hexcess⟩
  let I := win n x y hxy.le
  let f := rows n B
  let F := melonSeamF a j f I (realSize n) x
  let G := melonSeamG a j f I (realSize n) y
  have hexcess' : -c * Real.sqrt (((j : ℝ) + 1) * x) < F s + G s := hexcess
  let k : ℝ := (j : ℝ) + 1
  let R := Real.sqrt (k / x)
  let S := Real.sqrt (k * x)
  change -c * S < F s + G s at hexcess'
  have hk : 0 < k := by dsimp [k]; positivity
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hk hx)
  have hS : 0 < S := Real.sqrt_pos.mpr (mul_pos hk hx)
  have hS' : S = rankScale j * Real.sqrt x := Real.sqrt_mul hk.le _
  have hxR : x * R = S := by
    dsimp [R]
    rw [Real.sqrt_div hk.le, hS', show rankScale j = Real.sqrt k from rfl]
    field_simp
    nlinarith [Real.sq_sqrt hx.le]
  have hmain : Real.sqrt (2 * k * x) = Real.sqrt 2 * S := by rw [mul_assoc, Real.sqrt_mul (by
    norm_num : (0 : ℝ) ≤ 2)]
  have herror : d * rankScale j = c / 4 * S := by rw [hS', hd]; ring
  have htop (i) : finish n (z i j) ≤ finish n y := (rescaledMelonTime_strictMono _).monotone (hj i)
  let t (i) : Icc (start n x) (finish n y) := ⟨finish n (z i j), (hclock i).1.le, htop i⟩
  let r : Icc (start n x) (finish n y) := ⟨finish n y, hxy.le, le_rfl⟩
  -- The two-sided longbound gives the upper prefix estimates and the lower auxiliary estimate.
  have hF (i) : F (t i) ≤ (2 * Real.sqrt 2 - 2 * q i + c / 4) * S := by
    have h := le_trans (le_abs_self _) (seamF_good a j B x hx (z i) y d hxy.le
      (hclock i).1 (t i) rfl (hgoodF i))
    change F (t i) - 2 * x * (-q i * R) - 2 * Real.sqrt (2 * k * x) ≤ _ at h
    rw [hmain, herror] at h
    nlinarith only [h, congrArg (fun u => 2 * q i * u) hxR]
  have hFy : F r ≤ (2 * Real.sqrt 2 + c / 2) * S := by
    have h := le_trans (le_abs_self _) (seamF_good a j B x hx (fun _ => y) y d hxy.le
      hxy r rfl hgoodY)
    change F r - 2 * x * y - 2 * Real.sqrt (2 * k * x) ≤ _ at h
    rw [hmain, herror] at h
    rw [herror] at hdr
    linarith only [h, hdr]
  have hG (i) : G (t i) ≤ (-1 / q i + c / 2) * S := by
    have hiy := (hclock i).2.le.trans (htop i)
    let w : Icc (start n (v i)) (finish n y) := ⟨finish n (z i j), (hclock i).2.le, htop i⟩
    have h := neg_le_of_abs_le (seamF_good a j B (v i) (hv i) (z i) y d hiy
      (hclock i).2 w rfl (hgoodV i))
    have hb := melon_jump_auxiliary_prefix_center hk hx (hqpos i)
    have ht := melonSeamG_le_auxiliary_passage a j f I (win n (v i) y hiy)
      (realSize n) (v i) y (t i) w rfl rfl
    rw [seamH_eq a j B (v i) y hiy] at ht
    have hh := (le_abs_self _).trans
      (le_of_not_gt (hgoodH i) : |preliminaryAirySheet f (v i,y)| ≤ d * rankScale j)
    change - (d * rankScale j) ≤ melonSeamF a j f (win n (v i) y hiy) (realSize n) (v i) w -
      2 * (v i) * (-q i * R) - 2 * Real.sqrt (2 * k * (v i)) at h
    change melonSeamF a j f (win n (v i) y hiy) (realSize n) (v i) w + G (t i)
      ≤ preliminaryAirySheet f (v i,y) at ht
    change 2 * Real.sqrt (2 * k * (v i)) + 2 * (v i) * (-q i * R) = S / q i at hb
    rw [herror] at h hh
    have hlower : S / q i - c / 4 * S ≤ melonSeamF a j f (win n (v i) y hiy)
        (realSize n) (v i) w := by linarith only [h, hb]
    calc
      G (t i) ≤ c / 4 * S - (S / q i - c / 4 * S) := by linarith only [ht, hh, hlower]
      _ = _ := by ring
  -- Zero-start pinning bounds the suffix everywhere by H(0,y).
  have hG0 : G s ≤ c / 4 * S := by
    let w : Icc (start n 0) (finish n y) := ⟨s, (by
      have hp : 0 ≤ start n x := by unfold start airySheetPhysicalStart; positivity
      simpa [start, airySheetPhysicalStart] using hp.trans s.property.1), s.property.2⟩
    have ⟨hz, ho⟩ := rows_zero_order n B
    have hw := melonSeamG_le_H_zero a j f (win n 0 y h0y.le) (realSize n) y w
      (by simp [start, airySheetPhysicalStart]) hz (fun i l hil u _ => ho u hil)
    change G s ≤ _ at hw
    rw [seamH_eq a j B 0 y h0y.le] at hw
    exact hw.trans ((le_abs_self _).trans (herror ▸
      (le_of_not_gt hgood0 : |preliminaryAirySheet f (0,y)| ≤ d * rankScale j)))
  -- Convert the far condition into separation in the normalized mesh coordinate.
  let b := -(airySheetClockInverse (size n) s) / R
  have hbs : airySheetClockInverse (size n) s = -b * R := by dsimp [b]; field_simp
  have hpeak : Real.sqrt (k / (2 * x)) = Real.sqrt 2 / 2 * R := by
    dsimp [R]
    rw [Real.sqrt_div hk.le, Real.sqrt_div hk.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hbf : η ≤ |b - Real.sqrt 2 / 2| := by
    have he : ε * rankScale j = (ε * Real.sqrt x) * R := by
      dsimp [R, rankScale, k]
      rw [Real.sqrt_div (by positivity)]
      field_simp
    change ε * rankScale j < |airySheetClockInverse (size n) s + Real.sqrt (k / (2 * x))| at hfar
    rw [he, hbs, hpeak, ← add_mul, abs_mul, abs_of_pos hR] at hfar
    have hb' := lt_of_mul_lt_mul_right hfar hR.le
    have heq : -b + Real.sqrt 2 / 2 = -(b - Real.sqrt 2 / 2) := by ring
    rw [heq, abs_neg] at hb'
    exact hηε.trans hb'.le
  have hmF := melonSeamF_mono a j f I (realSize n) x
  have hmG := melonSeamG_antitone a j f I (realSize n) y
  have he : finish n (-b * R) = s.val := by rw [← hbs, finish_inverse]
  have ht_le (i) (hi : b ≤ q i) : t i ≤ s := by
    change finish n (-q i * R) ≤ s.val
    rw [← he]
    exact (rescaledMelonTime_strictMono _).monotone (by linarith only [mul_le_mul_of_nonneg_right hi
      hR.le])
  have hs_le (i) (hi : q i ≤ b) : s ≤ t i := by
    change s.val ≤ finish n (-q i * R)
    rw [← he]
    exact (rescaledMelonTime_strictMono _).monotone (by linarith only [mul_le_mul_of_nonneg_right hi
      hR.le])
  have hsum {A D : ℝ} (hF : F s ≤ A * S) (hG : G s ≤ D * S) (h : A + D ≤ -c) : False :=
    hexcess'.not_ge ((add_le_add hF hG).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right h
      hS.le))
  by_cases hlarge : 2 ≤ b
  · -- Large parameter exterior: F(z₂) + H(0,y).
    have h : F s ≤ _ := (hmF (hs_le (Fin.last m) (hq2.trans_le hlarge))).trans (hF (Fin.last m))
    rw [hq2] at h
    exact hsum h hG0 (by linarith only [outer_region_deficit, hc4])
  by_cases hsmall : b ≤ 1 / 4
  · -- Small parameter exterior: F(y) + G(z₁/₄).
    have h : G s ≤ _ := (hmG (ht_le 0 (hsmall.trans_eq hq0.symm))).trans (hG 0)
    rw [hq0] at h
    norm_num at h
    exact hsum ((hmF (show s ≤ r from s.property.2)).trans hFy) h
      (by linarith only [outer_region_deficit, hc4])
  -- Interior: monotonicity brackets the seam and the rounded deficit absorbs the errors.
  have hm : b ∈ Icc (1 / 4 : ℝ) 2 := ⟨(lt_of_not_ge hsmall).le, (lt_of_not_ge hlarge).le⟩
  obtain ⟨l, u, hl, hu, hgap⟩ := hbracket b hm
  have hdft := rounded_jump_deficit hm.1 hm.2 hl hu
    (show b - q l ≤ η ^ 2 / 36 by linarith only [hgap, hu])
    (show q u - b ≤ η ^ 2 / 36 by linarith only [hgap, hl]) hη.le le_rfl hbf
  have hcoef : 2 * Real.sqrt 2 - 2 * q l + c / 4 + (-1 / q u + c / 2) =
      (2 * Real.sqrt 2 - 2 * q l - 1 / q u) + 3 * c / 4 := by ring
  exact hsum ((hmF (hs_le l hl)).trans (hF l)) ((hmG (ht_le u hu)).trans (hG u))
    (by rw [hcoef]; nlinarith only [hdft, hcη, sq_nonneg η])

include hB hind in
/-- DOV `L:zk-unif-bound`, `E:triangle2` to `E:with-part`, bounds the
probability of a seam that is both far away and above the deficit threshold. The core uses `brownian_melon_longbound`
from DL-PROVE-DOV-ACTUAL-MELON-LONGBOUND. -/
theorem brownian_melon_far_seam_summable_of_deps
    (h_brownian_melon_longbound : ∀ (x : ℝ) (hx : 0 < x) (z : ℕ+ → ℝ) (ε : ℝ) (_hε : 0 < ε),
    (∑' k : ℕ+, Filter.limsup (fun n : ℕ =>
      if hk : k.val - 1 ≤ n then
        if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) < rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (z
          k) then
          (brownianMelonCenteredPrefixLaw n (k.val - 1) hk x (z k) hx ht).toMeasure
            {v | ε * Real.sqrt k.val < |v - 2 * Real.sqrt (2 * k.val * x)|}
        else 0
      else 0) atTop) ≠ ∞)
    (x : ℝ) (hx : 0 < x) (y : ℝ) (ε : ℝ) (hε : 0 < ε) :
    let c := (min 1 (ε * Real.sqrt x)) ^ 2 / 4
    (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
      if hj : j < n then
        let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
        let l := airySheetPhysicalStart N x
        let r := rescaledMelonTime N y
        if hg : l ≤ r then
          let I : TimeInterval := ⟨(l, r), hg⟩
          let size : {s : ℝ // 0 < s} := ⟨(n + 1 : ℝ), by positivity⟩
          β.toMeasure {B | ∃ s : Icc l r,
            ε * Real.sqrt (j + 1) < |airySheetClockInverse N s + Real.sqrt ((j + 1) / (2 * x))| ∧
            let f : RowProfiles (((n - j - 1) + 1) + j) := fun i =>
              sheetMelonRows (sheetBrownianMelon n B) ⟨i.val, by omega⟩
            (-c) * Real.sqrt ((j + 1) * x) < melonSeamF (n - j - 1) j f I size x s +
                melonSeamG (n - j - 1) j f I size y s}
        else 0
      else 0) atTop) ≠ ∞ := by
  let η := min 1 (ε * Real.sqrt x)
  let c := η ^ 2 / 4
  change (∑' j, limsup (farSeam β x y ε c j) atTop) ≠ ∞
  have hsx := Real.sqrt_pos.mpr hx
  have hη : 0 < η := lt_min (by norm_num) (mul_pos hε hsx)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc4 : c ≤ 1 / 4 := by
    have h1 : η ≤ 1 := min_le_left _ _
    dsimp [c]
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr h1)]
  let d := c / 4 * Real.sqrt x
  have hd : 0 < d := by dsimp [d]; positivity
  -- The mesh is chosen before either size or rank.
  obtain ⟨m, _, _, hq0, hq2, hq, hbracket, _⟩ := melon_jump_finite_mesh_reduction η hη
  let q (i : Fin (m + 1)) : ℝ := 1 / 4 + (7 / 4) * (i.val / (m : ℝ))
  have hqpos (i) : 0 < q i := lt_of_lt_of_le (by norm_num) (hq i).1
  let v (i : Fin (m + 1)) := x / (2 * q i ^ 2)
  have hv (i) : 0 < v i := by dsimp [v]; positivity
  let z (i : Fin (m + 1)) (j : ℕ) := -q i * Real.sqrt (((j : ℝ) + 1) / x)
  let E : Option (Fin (m + 1)) ⊕ (Fin (m + 1) ⊕ Option (Fin (m + 1))) →
      ℕ → ℕ → Set SheetBrownianEnvironment :=
    Sum.elim
      (fun i => (i.elim (prefixBad x hx (fun _ => y) d) fun i => prefixBad x hx (z i) d))
      (Sum.elim (fun i => prefixBad (v i) (hv i) (z i) d)
        (fun i => i.elim (fullBad 0 y d) fun i => fullBad (v i) y d))
  have hp u hu w := prefixBad_summable β hB hind u hu w d
    (h_brownian_melon_longbound u hu (fun k => w (k.val - 1)) d hd)
  have hf := fullBad_summable β hB hind
  apply tsum_limsup_le_finite _ (fun i j n => β.toMeasure (E i j n))
    (fun j => tsum_limsup_ne_top_bounded _ (farSeam_le_one β x y ε c j))
  · rintro ((_|i)|i|(_|i))
    · exact hp x hx _
    · exact hp x hx _
    · exact hp (v i) (hv i) _
    · exact hf 0 y d le_rfl hd
    · exact hf (v i) y d (hv i).le hd
  -- Only the upper endpoint and the bounded endpoint drift require large rank.
  have hnodes : ∀ᶠ j in atTop, ∀ i, z i j ≤ y := by
    rw [Filter.eventually_all]
    intro i
    have ht := (rankScale_tendsto.atTop_div_const hsx).const_mul_atTop (hqpos i)
    filter_upwards [ht.eventually_ge_atTop (-y)] with j hj
    dsimp [z, rankScale] at *
    rw [Real.sqrt_div (by positivity)]
    linarith only [hj]
  filter_upwards [hnodes, (rankScale_tendsto.const_mul_atTop hd).eventually_ge_atTop (2 * x * y)]
    with j hj hdr
  -- For this rank all physical mesh clocks are eventually strictly legal.
  have hclock := Filter.eventually_all.mpr fun i => (clock_eventually x (z i j)).and
    (clock_eventually (v i) (z i j))
  filter_upwards [eventually_gt_atTop j, hclock, clock_eventually x y, clock_eventually 0 y] with
    n hjn hclock hxy h0y
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 + j := ⟨n - j - 1, by omega⟩
  rw [farSeam_eq β a j x y ε c hxy.le]
  refine (measure_mono (t := ⋃ i, E i j (a + 1 + j)) ?_).trans (measure_iUnion_fintype_le _ _)
  intro B hfar
  by_contra hbad
  have hgood (i) : B ∉ E i j (a + 1 + j) := fun hi => hbad (Set.mem_iUnion.mpr ⟨i, hi⟩)
  exact mesh_seam_exclusion q hq0 hq2 hqpos a j B x y ε hx η hη (min_le_right _ _)
    hbracket c d hc4 rfl rfl hxy h0y hdr hv hj hclock
    (fun i => hgood (.inl (some i))) (fun i => hgood (.inr (.inl i))) (hgood (.inl none))
    (fun i => hgood (.inr (.inr (some i)))) (hgood (.inr (.inr none))) hfar

local macro "realJump(" n:term ", " B:term ", " j:term ", " x:term ", " y:term ", " hx:term ")" :
  term =>
  `(if hj : $j < $n then
      let N : ℕ+ := ⟨$n + 1, Nat.succ_pos $n⟩
      let l := airySheetPhysicalStart N $x
      let r := rescaledMelonTime N $y
      if hg : l ≤ r then sheetMelonJumpAt (sheetBrownianMelon $n $B) ⟨(l, r), hg⟩
        (by have h : 0 < $x := $hx; dsimp [l, airySheetPhysicalStart]; positivity) ⟨$j, hj⟩
      else 0
    else 0)

include hB hind in
/-- DOV `L:zk-unif-bound` and `E:Hnxy` give the pointwise summable
large-rank deviations of the actual greatest-optimizer jump. This core uses `brownian_melon_longbound`
from DL-PROVE-DOV-ACTUAL-MELON-LONGBOUND. -/
theorem brownian_melon_jump_pointwise_summable_of_deps
    (h_brownian_melon_longbound : ∀ (x : ℝ) (hx : 0 < x) (z : ℕ+ → ℝ) (ε : ℝ) (_hε : 0 < ε),
    (∑' k : ℕ+, Filter.limsup (fun n : ℕ =>
      if hk : k.val - 1 ≤ n then
        if ht : 2 * x * (n + 1 : ℝ) ^ (-(1 / 3 : ℝ)) < rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ (z
          k) then
          (brownianMelonCenteredPrefixLaw n (k.val - 1) hk x (z k) hx ht).toMeasure
            {v | ε * Real.sqrt k.val < |v - 2 * Real.sqrt (2 * k.val * x)|}
        else 0
      else 0) atTop) ≠ ∞)
    (x : ℝ) (hx : 0 < x) (y : ℝ) (ε : ℝ) (hε : 0 < ε) :
    (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
      β.toMeasure {B | ε * Real.sqrt (j + 1) <
        |realJump(n, B, j, x, y, hx) + Real.sqrt ((j + 1) / (2 * x))|}) atTop) ≠ ∞ := by
  let c := (min 1 (ε * Real.sqrt x)) ^ 2 / 4
  let e := c / 2 * Real.sqrt x
  have hc : 0 < c := by dsimp [c]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  let p (j n : ℕ) : Set SheetBrownianEnvironment := {B | ε * Real.sqrt (j + 1) <
      |realJump(n, B, j, x, y, hx) + Real.sqrt ((j + 1) / (2 * x))|}
  change (∑' j, limsup (fun n => β.toMeasure (p j n)) atTop) ≠ ∞
  apply tsum_limsup_le_finite _ (fun i : Bool => if i then farSeam β x y ε c
    else fun j n => β.toMeasure (fullBad x y e j n))
    (fun j => tsum_limsup_ne_top_bounded _ (fun _ => prob_le_one))
  · rintro (_|_)
    · exact fullBad_summable β hB hind x y e hx.le he
    · exact brownian_melon_far_seam_summable_of_deps β hB hind h_brownian_melon_longbound x hx y ε
      hε
  refine .of_forall fun j => ?_
  filter_upwards [eventually_gt_atTop j, clock_eventually x y] with n hjn hxy
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 + j := ⟨n - j - 1, by omega⟩
  let n := a + 1 + j
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, farSeam_eq β a j x y ε c
    hxy.le]
  refine (measure_mono (t := farSet a j n rfl x y ε c hxy.le ∪ fullBad x y e j n) ?_).trans
    (measure_union_le _ _)
  intro B hfar
  let I := win n x y hxy.le
  let T := greatestOptimizer (rows n B) I
  let i : Fin n := ⟨a, by dsimp [n]; omega⟩
  let s : Icc (start n x) (finish n y) := ⟨T.val i, T.property.1.1 i, T.property.1.2 i⟩
  have hi : (⟨j, hjn⟩ : Fin n).rev = i := Fin.ext (by
    simp only [i, Fin.val_rev, n]; omega)
  simp only [p, Set.mem_ofPred_eq, dite_eq_left hjn, dite_eq_left hxy.le, sheetMelonJumpAt,
    hi] at hfar
  -- The greatest optimizer attains the full passage at its incoming jump.
  have hseam := melonSeam_at_greatestOptimizer a j (rows n B) I (realSize n) x y
  dsimp only at hseam
  rw [seamH_eq a j B x y hxy.le] at hseam
  let S := Real.sqrt (((j : ℝ) + 1) * x)
  by_cases hH : -c * S < preliminaryAirySheet (rows n B) (x,y)
  · exact Or.inl ⟨s, hfar, hseam.symm ▸ hH⟩
  · -- A far jump outside the seam event forces the lower tail of H(x,y).
    have hs : 0 < S := by dsimp [S]; positivity
    have heq : e * rankScale j = c / 2 * S := by
      dsimp [S, e, rankScale]
      rw [Real.sqrt_mul (show 0 ≤ (j : ℝ) + 1 by positivity)]
      ring
    apply Or.inr
    simp only [fullBad, mem_ofPred_eq, heq]
    exact (show c / 2 * S < -preliminaryAirySheet (rows n B) (x,y) by
      linarith only [le_of_not_gt hH, mul_pos hc hs]).trans_le (neg_le_abs _)

end BrownianEnvironment
end PathLaws.DL
