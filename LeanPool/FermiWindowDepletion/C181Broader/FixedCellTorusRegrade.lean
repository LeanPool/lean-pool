/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellHardActionLimit
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellHardActionLimit
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentExteriorFloor
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellMonicLogNorm
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Torus Regrade -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the torus regrading map. -/
local instance regradeHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance regradeHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem fixedCell_regrade_monic_energy_le_one {d n : ℕ} {F : Set (Fin d → ℝ)}
    {E : Set (UnitAddTorus (Fin d))} {k : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) :
    fixedCellL2OptimalSq F E n k ≤ 1 := by
  let p : LaurentCoeffs d := AddMonoidAlgebra.single k 1
  have hM : fixedCellMonic F n k p := fixedCell_monic_single hk
  have hB : BddBelow (fixedCellMonicEnergyValues F E n k) := ⟨0, by
    rintro _ ⟨v, _, rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _⟩
  have hval (z) : ‖fixedCellLaurentAt z p‖^2 ≤ 1 := by
    have one : ‖fixedCellLaurentAt z p‖ ≤ 1 := by
      dsimp only [p]
      rw [fixedCellLaurentAt_readback, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
      · rw [one_mul]
        exact ((UnitAddTorus.mFourier k).norm_coe_le_norm z).trans_eq (UnitAddTorus.mFourier_norm
          (n:=k))
      · simp
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) one 2
  have bound : fixedCellExteriorEnergy E p ≤ 1 := by
    calc
      _ ≤ ∫ _z in E, (1 : ℝ) := by
        apply setIntegral_mono (f:=fun z => ‖fixedCellLaurentAt z p‖^2) (g:=fun _ => (1 : ℝ))
        · exact ((fixedCellLaurentAt_continuous p).norm.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _) |>.integrableOn
        · exact (integrable_const _).integrableOn
        · exact hval
      _ ≤ ∫ _z : UnitAddTorus (Fin d), (1 : ℝ) :=
        setIntegral_le_integral (integrable_const _) (ae_of_all _ fun _ => zero_le_one)
      _ = 1 := by simp [integral_const, measureReal_def]
  exact (csInf_le hB ⟨p, hM, rfl⟩).trans bound

private theorem fixedCell_regrade_monic_energy_pos {d n : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (K : Finset (LaurentModes d))
    (H : Set (PhysicalSpace d)) (hH : IsCompact H) (hCv : Convex ℝ H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL))
    {F : Set (Fin d → ℝ)} (hK : ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n)
    {p : LaurentCoeffs d} {k : LaurentModes d} (hp : fixedCellMonic F n k p) :
    0 < fixedCellExteriorEnergy (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ p := by
  let hh := inv_pos.mpr hL
  let g := forwardTorusSource p.coeff.support p.coeff
  have gBand : g ∈ eq10TorusBand K := (eq10TorusBand_iff K g).2 fun i hi => by
    dsimp only [g]
    rw [fixedCell_forwardTorusSource_coeff, ite_eq_right (fun mem => hi ((hK i).2 (hp.2 i mem).1))]
  let v : eq10TorusBand K := ⟨g, gBand⟩
  have pk : k ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hp.1]; exact one_ne_zero)
  have gk : eq10TorusCoeff k g = 1 := by
    rw [eq10TorusCoeff_apply]
    dsimp only [g]
    rw [fixedCell_forwardTorusSource_coeff, ite_eq_left pk, hp.1]
  have vn : v ≠ 0 := by
    intro h
    have gz : g = 0 := congrArg Subtype.val h
    rw [gz, map_zero] at gk
    exact zero_ne_one gk
  let G := eq10TorusInside hh K H inside
  have gap : ‖G‖ < 1 := eq10TorusInside_norm_lt_one hd hL K H hH.measurableSet hSmall inside
  have strict : ‖G v‖ < ‖v‖ := (G.le_opNorm v).trans_lt
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right gap (norm_pos_iff.mpr vn))
  have hpos : 0 < ‖v‖^2 - ‖G v‖^2 :=
    sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).2 strict)
  change 0 < ∫ z, ‖fixedCellLaurentAt z p‖^2
    ∂((volume : Measure (UnitAddTorus (Fin d))).restrict (interior (fixedCellAngularWindow hh H))ᶜ)
  rw [fixedCell_closed_exterior_restrict_eq hh H hH hCv inside]
  change 0 < ∫ z in (fixedCellAngularWindow hh H)ᶜ, ‖fixedCellLaurentAt z p‖^2
  rw [← fixedCell_laurent_exterior_energy hh H hH.measurableSet inside p]
  exact hpos

private theorem fixedCell_regrade_actual_action {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (F : Set (Fin d → ℝ)) (hF : IsCompact F) (A : Set (PhysicalSpace d))
    (hAc : IsCompact A) (hAv : Convex ℝ A)
    {s M : ℝ} (hs : 0 < s) (body : ∀ x ∈ A, ‖x‖ ≤ M) (small : s * M ≤ Real.pi / 4)
    (K : Finset (LaurentModes d)) (hK : ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n)
    {a : ℝ}
    (hAct : ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
      (inside : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
      IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) K ((s * (n : ℝ)) • A) inside) 0 a) :
    let E := (interior ((fun x : PhysicalSpace d => fun i =>
      ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle)) '' A))ᶜ
    a = ∑ k ∈ K, -Real.log (fixedCellL2OptimalSq F E n k) ∧
      ∀ k ∈ K, 0 < fixedCellL2OptimalSq F E n k ∧ fixedCellL2OptimalSq F E n k ≤ 1 := by
  classical
  obtain ⟨hL, inside, act⟩ := hAct
  let H := (s * (n : ℝ)) • A
  let hh := inv_pos.mpr hL
  have hsH : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ 2 * Real.pi * (n : ℝ) / 8 :=
    (fixedCell_physical_geometry hn A hs body small hL).2.1
  have hHC : IsCompact H := hAc.smul _
  have hHV : Convex ℝ H := hAv.smul _
  obtain ⟨K', e, he, _, opt, eqAct⟩ := fixedCell_closed_exterior_gram_action (n:=n) hd F hF
    hL H hHC hHV hsH inside
  have eK : K'=K := Finset.ext fun k => (he k).trans (hK k).symm
  subst K'
  have same := fixedCell_printed_same_angular_window hn s A hL inside
  let E := (interior (fixedCellAngularWindow hh H))ᶜ
  have aeq : a = -∑ i, Real.log (fixedCellL2OptimalSq F E n (e i).val) := by
    obtain ⟨Z, b, _⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=Lp ℂ 2 ((volume : Measure (PhysicalSpace
      d)).restrict H))
    exact tendsto_nhds_unique (act b) (eqAct b)
  have repr : a = ∑ k ∈ K, -Real.log (fixedCellL2OptimalSq F E n k) := by
    rw [aeq, ← Finset.sum_neg_distrib]
    exact fixedCell_sum_lex_equiv e (fun k => -Real.log (fixedCellL2OptimalSq F E n k))
  have bnd (k : LaurentModes d) (hk : k ∈ K) :
      0 < fixedCellL2OptimalSq F E n k ∧ fixedCellL2OptimalSq F E n k ≤ 1 := by
    let j := e.symm ⟨k, hk⟩
    have ej : (e j).val = k := congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)
    obtain ⟨p, hp, hOpt⟩ := opt j
    rw [ej] at hp hOpt
    refine ⟨?_, fixedCell_regrade_monic_energy_le_one ((hK k).1 hk)⟩
    rw [← hOpt]
    exact fixedCell_regrade_monic_energy_pos hd hL K H hHC hHV hsH inside hK hp
  change _ ∧ _
  have all : a = ∑ k ∈ K, -Real.log (fixedCellL2OptimalSq F E n k) ∧
      ∀ k ∈ K, 0 < fixedCellL2OptimalSq F E n k ∧ fixedCellL2OptimalSq F E n k ≤ 1 :=
    ⟨repr, bnd⟩
  dsimp only [E] at all
  rw [same] at all
  exact all

private theorem fixedCell_regrade_same_Haar_mono {d n m : ℕ} (F F' : Set (Fin d → ℝ))
    (E : Set (UnitAddTorus (Fin d))) (K K' : Finset (LaurentModes d))
    (hK : ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n)
    (hK' : ∀ k, k ∈ K' ↔ k ∈ fixedCellLaurentGrade F' m)
    (nest : (n : ℝ) • F ⊆ (m : ℝ) • F')
    (p' : ∀ k ∈ K', 0 < fixedCellL2OptimalSq F' E m k ∧ fixedCellL2OptimalSq F' E m k ≤ 1) :
    (∑ k ∈ K, -Real.log (fixedCellL2OptimalSq F E n k)) ≤
      ∑ k ∈ K', -Real.log (fixedCellL2OptimalSq F' E m k) := by
  have grow : ∀ k, k ∈ fixedCellLaurentGrade F n → k ∈ fixedCellLaurentGrade F' m :=
    fun _ h => nest h
  have sub : K ⊆ K' := fun k h => (hK' k).2 (grow k ((hK k).1 h))
  calc
    _ ≤ ∑ k ∈ K, -Real.log (fixedCellL2OptimalSq F' E m k) := by
      apply Finset.sum_le_sum
      intro k hk
      have dom : fixedCellMonicEnergyValues F E n k ⊆ fixedCellMonicEnergyValues F' E m k := by
        rintro _ ⟨p, mP, rfl⟩
        refine ⟨p, ⟨mP.1, ?_⟩, rfl⟩
        intro j hj
        exact ⟨grow j (mP.2 j hj).1, (mP.2 j hj).2⟩
      have nonempty : (fixedCellMonicEnergyValues F E n k).Nonempty :=
        ⟨_, ⟨_, fixedCell_monic_single ((hK k).1 hk), rfl⟩⟩
      have bdd : BddBelow (fixedCellMonicEnergyValues F' E m k) :=
        ⟨0, by rintro _ ⟨p, _, rfl⟩; exact integral_nonneg fun _ => sq_nonneg _⟩
      have h := csInf_le_csInf bdd nonempty dom
      exact neg_le_neg (Real.log_le_log (p' k (sub hk)).1 h)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun k hk _ =>
      neg_nonneg.mpr (Real.log_nonpos (p' k hk).1.le (p' k hk).2)

private theorem fixedCell_regrade_smul_subset {d : ℕ} {F : Set (Fin d → ℝ)}
    (cF : Convex ℝ F) (f0 : (0 : Fin d → ℝ) ∈ F) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (h : a ≤ b) : a • F ⊆ b • F := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
  have mem : (a / b) • y ∈ F := (cF.starConvex f0).smul_mem hy
    (div_nonneg ha hb.le) ((div_le_one hb).2 h)
  exact Set.mem_smul_set.mpr ⟨_, mem, by rw [smul_smul, mul_div_cancel₀ _ hb.ne']⟩

/-- Exact homothetic grade law for the same fixed normalized Haar aperture,
with arbitrary real dilation β>0. The two limits are exactly the native
fixed-cell action limits established at Eq. (8). No monotonicity axiom,
comparison of moving tori, or plane limit enters this step. -/
theorem fixedCell_printed_torus_homothetic_regrade {d : ℕ} (hd : 0 < d)
    (F : Set (Fin d → ℝ)) (hF : IsCompact F) (cF : Convex ℝ F)
    (f0 : (0 : Fin d → ℝ) ∈ F) (A : Set (PhysicalSpace d))
    (hAc : IsCompact A) (hAv : Convex ℝ A)
    {s M β : ℝ} (hs : 0 < s) (hb : 0 < β)
    (body : ∀ x ∈ A, ‖x‖ ≤ M) (small : s * M ≤ Real.pi / 4)
    (K Kβ : ℕ → Finset (LaurentModes d)) (a aβ : ℕ → ℝ) {T Tβ : ℝ}
    (hK : ∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade F n)
    (hKβ : ∀ n k, k ∈ Kβ n ↔ k ∈ fixedCellLaurentGrade (β • F) n)
    (hAct : ∀ n : ℕ, 0 < n → ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
      (inside : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
      IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (K n) ((s * (n : ℝ)) • A) inside) 0
        (a n))
    (hActβ : ∀ n : ℕ, 0 < n → ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
      (inside : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
      IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (Kβ n) ((s * (n : ℝ)) • A) inside) 0
        (aβ
        n))
    (lim : Tendsto (fun n : ℕ => a n / (s * (n : ℝ))^(d + 1)) atTop (𝓝 T))
    (limβ : Tendsto (fun n : ℕ => aβ n / (s * (n : ℝ))^(d + 1)) atTop (𝓝 Tβ)) :
    Tβ = β^(d + 1) * T := by
  let E := (interior ((fun x : PhysicalSpace d => fun i =>
    ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle)) '' A))ᶜ
  let lo (n : ℕ) := ⌊β * (n : ℝ)⌋₊
  let hi (n : ℕ) := ⌈β * (n : ℝ)⌉₊
  have loTop : Tendsto lo atTop atTop := tendsto_nat_floor_mul_atTop β hb
  have hiTop : Tendsto hi atTop atTop := by
    exact tendsto_nat_ceil_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hb)
  have loRat : Tendsto (fun n : ℕ => (lo n : ℝ) / (n : ℝ)) atTop (𝓝 β) := by
    exact (tendsto_nat_floor_mul_div_atTop hb.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hiRat : Tendsto (fun n : ℕ => (hi n : ℝ) / (n : ℝ)) atTop (𝓝 β) := by
    exact (tendsto_nat_ceil_mul_div_atTop hb.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let cap (m n : ℕ) := a m / (s * (m : ℝ))^(d + 1) * ((m : ℝ) / (n : ℝ))^(d + 1)
  have scale (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      cap m n = a m / (s * (n : ℝ))^(d + 1) := by
    have mh : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have nh : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [cap]
    rw [div_pow, mul_pow, mul_pow]
    field_simp [pow_ne_zero _ hs.ne', pow_ne_zero _ mh.ne', pow_ne_zero _ nh.ne']
  have llo : Tendsto (fun n : ℕ => cap (lo n) n) atTop (𝓝 (T * β^(d + 1))) :=
    (lim.comp loTop).mul (loRat.pow _)
  have lhi : Tendsto (fun n : ℕ => cap (hi n) n) atTop (𝓝 (T * β^(d + 1))) :=
    (lim.comp hiTop).mul (hiRat.pow _)
  have bracket : ∀ᶠ n : ℕ in atTop, cap (lo n) n ≤ aβ n / (s * (n : ℝ))^(d + 1)
      ∧ aβ n / (s * (n : ℝ))^(d + 1) ≤ cap (hi n) n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      loTop.eventually (eventually_gt_atTop (0 : ℕ)), hiTop.eventually (eventually_gt_atTop (0 :
        ℕ))]
        with n hn hLo hHi
    have rn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨loEq, _⟩ := fixedCell_regrade_actual_action hd hLo F hF A hAc hAv hs body small
      (K (lo n)) (hK (lo n)) (hAct _ hLo)
    obtain ⟨hiEq, hiPos⟩ := fixedCell_regrade_actual_action hd hHi F hF A hAc hAv hs body small
      (K (hi n)) (hK (hi n)) (hAct _ hHi)
    obtain ⟨bEq, bPos⟩ := fixedCell_regrade_actual_action hd hn (β • F) (hF.smul β) A hAc hAv hs
      body small
      (Kβ n) (hKβ n) (hActβ n hn)
    have eqBody : (n : ℝ) • (β • F) = (β * (n : ℝ)) • F := by rw [smul_smul, mul_comm (n : ℝ)]
    have ilo : (lo n : ℝ) • F ⊆ (n : ℝ) • (β • F) := by
      rw [eqBody]
      exact fixedCell_regrade_smul_subset cF f0 (Nat.cast_nonneg _) (mul_pos hb rn)
        (Nat.floor_le (mul_nonneg hb.le rn.le))
    have ihi : (n : ℝ) • (β • F) ⊆ (hi n : ℝ) • F := by
      rw [eqBody]
      exact fixedCell_regrade_smul_subset cF f0 (mul_nonneg hb.le rn.le)
        (Nat.cast_pos.mpr hHi) (Nat.le_ceil _)
    have alo : a (lo n) ≤ aβ n := by
      rw [loEq, bEq]
      exact fixedCell_regrade_same_Haar_mono F (β • F) E _ _ (hK (lo n)) (hKβ n) ilo bPos
    have ahi : aβ n ≤ a (hi n) := by
      rw [bEq, hiEq]
      exact fixedCell_regrade_same_Haar_mono (β • F) F E _ _ (hKβ n) (hK (hi n)) ihi hiPos
    rw [scale _ _ hLo hn, scale _ _ hHi hn]
    exact ⟨div_le_div_of_nonneg_right alo (pow_nonneg (mul_pos hs rn).le _),
      div_le_div_of_nonneg_right ahi (pow_nonneg (mul_pos hs rn).le _)⟩
  have low := le_of_tendsto_of_tendsto llo limβ (bracket.mono fun _ h => h.1)
  have high := le_of_tendsto_of_tendsto limβ lhi (bracket.mono fun _ h => h.2)
  exact (le_antisymm high low).trans (mul_comm _ _)

end C181Broader
