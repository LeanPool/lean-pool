/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.Halves
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.ChamberSurvival

/-! # [DZ, Lemma 4.3]: three-process non-crossing bound

Dauvergne–Zhang, arXiv:2412.13032, Lemma 4.3. Let `X, Y, Z` be independent two-sided Brownian
motions with common diffusion `v > 0` and drifts in `[-D, D]`. Then

`P[X + Y < ε on [-1, 1], Z - Y < ε on [0, 1]] < C ε⁴ D⁴`

for all `D > 1` and `0 < ε < 1`, with `C` depending only on `v`.

Proof (as in DZ): the negative-time event is a two-row chamber event and the positive-time event
is the three-row chamber event `Z < Y + ε < 2ε - X`; they are independent because the two halves
of each two-sided path are independent. The Karlin–McGregor/Vandermonde bound
`rowLaw_equispaced_survival_le` gives `O(ε D)` and `O(ε³ D³)` for the two factors. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Brownian

open KPZDirectedLandscape.Brownian

/-- Negation preserves the standard one-sided Wiener law. -/
theorem map_neg_standardWienerPathLaw :
    (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map (fun w => -w) =
      (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) :=
  map_eq_standardWienerPathLaw _ continuous_neg.measurable
    PathLaws.DL.standardWienerPathLaw_isBrownian.neg

private theorem lemma43_indepFun_comp_eval {ι S T U : Type*} [Fintype ι] [MeasurableSpace S]
    [MeasurableSpace T] [MeasurableSpace U] (μ : ι → Measure S)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {f : S → T} {g : S → U}
    (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g (μ i)) :
    IndepFun (fun ω : ι → S => f (ω i)) (fun ω => g (ω i)) (Measure.pi μ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have hp := measurePreserving_eval μ i
  have e1 := hp.measure_preimage (hf hs).nullMeasurableSet
  have e2 := hp.measure_preimage (hg ht).nullMeasurableSet
  have e3 := hp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet
  change Measure.pi μ (Function.eval i ⁻¹' (f ⁻¹' s)) = _ at e1
  change Measure.pi μ (Function.eval i ⁻¹' (g ⁻¹' t)) = _ at e2
  change Measure.pi μ (Function.eval i ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t)) = _ at e3
  change Measure.pi μ (Function.eval i ⁻¹' (f ⁻¹' s) ∩ Function.eval i ⁻¹' (g ⁻¹' t)) =
    Measure.pi μ (Function.eval i ⁻¹' (f ⁻¹' s)) * Measure.pi μ (Function.eval i ⁻¹' (g ⁻¹' t))
  rw [← preimage_inter, e1, e2, e3]
  exact h s t hs ht

/-- The selector of standardized halves used for the three paths. -/
@[expose] noncomputable def lemma43Half (v : ℝ≥0) (a : Fin 3 → ℝ) (i : Fin 3) (b : Bool) :
    C(ℝ, ℝ) → C(ℝ≥0, ℝ) :=
  if b then posHalf v (a i) else negHalf v (a i)

/-- Which half of which path feeds each chamber row: rows `inl` are the negative-time chamber,
rows `inr` the positive-time chamber. -/
@[expose] def lemma43Index : Fin 2 ⊕ Fin 3 → Fin 3 × Bool :=
  Sum.elim ![(0, false), (1, false)] ![(2, true), (1, true), (0, true)]

/-- Sign applied to each chamber row. -/
@[expose] def lemma43Sign : Fin 2 ⊕ Fin 3 → Bool :=
  Sum.elim ![false, true] ![false, false, true]

/-- The five chamber rows, as functions of the three two-sided paths. -/
@[expose] noncomputable def lemma43Row (v : ℝ≥0) (a : Fin 3 → ℝ) (j : Fin 2 ⊕ Fin 3)
    (ω : Fin 3 → C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
  (if lemma43Sign j then fun w => -w else id)
    (lemma43Half v a (lemma43Index j).1 (lemma43Index j).2 (ω (lemma43Index j).1))

private theorem lemma43_strictMono_fin2 {g : Fin 2 → ℝ} (h : g 0 < g 1) : StrictMono g :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h

private theorem lemma43_strictMono_fin3 {g : Fin 3 → ℝ} (h01 : g 0 < g 1) (h12 : g 1 < g 2) :
    StrictMono g :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    · exact h01
    · exact h12

private theorem lemma43Index_injective : Function.Injective lemma43Index := by
  decide

private theorem measurable_lemma43Half (v : ℝ≥0) (a : Fin 3 → ℝ) (i : Fin 3) (b : Bool) :
    Measurable (lemma43Half v a i b) := by
  cases b
  · exact measurable_negHalf v (a i)
  · exact measurable_posHalf v (a i)

private theorem lemma43_rows_iIndep {v : ℝ≥0} (hv : 0 < v) (a : Fin 3 → ℝ) :
    iIndepFun (fun j ω => lemma43Row v a j ω)
      (Measure.pi fun i => (brownianLaw v (a i) : Measure C(ℝ, ℝ))) := by
  have hcoord : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → C(ℝ, ℝ)) => ω i)
      (Measure.pi fun i => (brownianLaw v (a i) : Measure C(ℝ, ℝ))) :=
    iIndepFun_pi (X := fun _ (f : C(ℝ, ℝ)) => f) (fun _ => aemeasurable_id)
  have h6 := iIndepFun_split (fun (i : Fin 3) (ω : Fin 3 → C(ℝ, ℝ)) => ω i) hcoord
    (lemma43Half v a) (measurable_lemma43Half v a) (fun i =>
      lemma43_indepFun_comp_eval _ i (measurable_posHalf v (a i)) (measurable_negHalf v (a i))
        (indepFun_posHalf_negHalf hv (a i)))
  have h5 := (h6.precomp lemma43Index_injective).comp
    (fun j => if lemma43Sign j then fun w : C(ℝ≥0, ℝ) => -w else id)
    (fun j => by
      by_cases hj : lemma43Sign j
      · rw [ite_eq_left hj]
        exact continuous_neg.measurable
      · rw [ite_eq_right hj]
        exact measurable_id)
  exact h5

private theorem lemma43_row_hasLaw {v : ℝ≥0} (hv : 0 < v) (a : Fin 3 → ℝ)
    (j : Fin 2 ⊕ Fin 3) :
    HasLaw (fun ω => lemma43Row v a j ω)
      (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ))
      (Measure.pi fun i => (brownianLaw v (a i) : Measure C(ℝ, ℝ))) := by
  set i := (lemma43Index j).1
  have hev : HasLaw (fun ω : Fin 3 → C(ℝ, ℝ) => ω i) (brownianLaw v (a i) : Measure C(ℝ, ℝ))
      (Measure.pi fun i => (brownianLaw v (a i) : Measure C(ℝ, ℝ))) :=
    (measurePreserving_eval (fun i => (brownianLaw v (a i) : Measure C(ℝ, ℝ))) i).hasLaw
  have hhalf : HasLaw (lemma43Half v a i (lemma43Index j).2)
      (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ))
      (brownianLaw v (a i) : Measure C(ℝ, ℝ)) := by
    refine ⟨(measurable_lemma43Half v a i _).aemeasurable, ?_⟩
    cases (lemma43Index j).2
    · exact map_negHalf_brownianLaw hv (a i)
    · exact map_posHalf_brownianLaw hv (a i)
  have hsign : HasLaw (if lemma43Sign j then fun w : C(ℝ≥0, ℝ) => -w else id)
      (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ))
      (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) := by
    by_cases hj : lemma43Sign j
    · rw [ite_eq_left hj]
      exact ⟨continuous_neg.measurable.aemeasurable, map_neg_standardWienerPathLaw⟩
    · rw [ite_eq_right hj]
      exact ⟨aemeasurable_id, Measure.map_id⟩
  exact hsign.comp (hhalf.comp hev)

/-- The canonical-space form of [DZ, Lemma 4.3]: the event is dominated by the product of the
negative-time two-row chamber mass and the positive-time three-row chamber mass. -/
theorem pi_brownianLaw_lemma43_le {v : ℝ≥0} (hv : 0 < v) (a : Fin 3 → ℝ) (ε : ℝ) :
    (Measure.pi fun i => (brownianLaw v (a i) : Measure C(ℝ, ℝ)))
      {f | (∀ x ∈ Icc (-1 : ℝ) 1, f 0 x + f 1 x < ε) ∧ ∀ x ∈ Icc (0 : ℝ) 1, f 2 x - f 1 x < ε} ≤
    (PathLaws.DL.brownianRowLaw 2 : Measure (Fin 2 → C(ℝ≥0, ℝ)))
      {w | ∀ t : ℝ≥0, t ≤ 1 → StrictMono (fun i : Fin 2 =>
        ε / Real.sqrt v * ((i : ℕ) : ℝ) + w i t +
          ![-(a 0) / Real.sqrt v, a 1 / Real.sqrt v] i * (t : ℝ))} *
    (PathLaws.DL.brownianRowLaw 3 : Measure (Fin 3 → C(ℝ≥0, ℝ)))
      {w | ∀ t : ℝ≥0, t ≤ 1 → StrictMono (fun i : Fin 3 =>
        ε / Real.sqrt v * ((i : ℕ) : ℝ) + w i t +
          ![a 2 / Real.sqrt v, a 1 / Real.sqrt v, -(a 0) / Real.sqrt v] i * (t : ℝ))} := by
  classical
  set s := Real.sqrt (v : ℝ) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hv)
  let Q := Measure.pi fun i => (brownianLaw v (a i) : Measure C(ℝ, ℝ))
  let A2 : Set (Fin 2 → C(ℝ≥0, ℝ)) := {w | ∀ t : ℝ≥0, t ≤ 1 → StrictMono (fun i : Fin 2 =>
    ε / s * ((i : ℕ) : ℝ) + w i t + ![-(a 0) / s, a 1 / s] i * (t : ℝ))}
  let A3 : Set (Fin 3 → C(ℝ≥0, ℝ)) := {w | ∀ t : ℝ≥0, t ≤ 1 → StrictMono (fun i : Fin 3 =>
    ε / s * ((i : ℕ) : ℝ) + w i t + ![a 2 / s, a 1 / s, -(a 0) / s] i * (t : ℝ))}
  have hA2 : MeasurableSet A2 := measurableSet_rowChamber 2 _ _
  have hA3 : MeasurableSet A3 := measurableSet_rowChamber 3 _ _
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 3 => C(ℝ≥0, ℝ))
  let J : (Fin 3 → C(ℝ, ℝ)) → (Fin 2 ⊕ Fin 3 → C(ℝ≥0, ℝ)) := fun ω j => lemma43Row v a j ω
  have hJ : HasLaw J (Measure.pi fun _ : Fin 2 ⊕ Fin 3 =>
      (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) Q :=
    iIndepFun.hasLaw_pi (lemma43_row_hasLaw hv a) (lemma43_rows_iIndep hv a)
  have hT : MeasurableSet (e ⁻¹' (A2 ×ˢ A3)) := e.measurable (hA2.prod hA3)
  -- The event forces both chamber orderings.
  have r0 (f : Fin 3 → C(ℝ, ℝ)) : lemma43Row v a (Sum.inl 0) f = negHalf v (a 0) (f 0) := rfl
  have r1 (f : Fin 3 → C(ℝ, ℝ)) : lemma43Row v a (Sum.inl 1) f = -negHalf v (a 1) (f 1) := rfl
  have r2 (f : Fin 3 → C(ℝ, ℝ)) : lemma43Row v a (Sum.inr 0) f = posHalf v (a 2) (f 2) := rfl
  have r3 (f : Fin 3 → C(ℝ, ℝ)) : lemma43Row v a (Sum.inr 1) f = posHalf v (a 1) (f 1) := rfl
  have r4 (f : Fin 3 → C(ℝ, ℝ)) : lemma43Row v a (Sum.inr 2) f = -posHalf v (a 0) (f 0) := rfl
  have hu : 0 < s⁻¹ := inv_pos.2 hs
  have hsub : {f : Fin 3 → C(ℝ, ℝ) | (∀ x ∈ Icc (-1 : ℝ) 1, f 0 x + f 1 x < ε) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, f 2 x - f 1 x < ε} ⊆ J ⁻¹' (e ⁻¹' (A2 ×ˢ A3)) := by
    rintro f ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · change ∀ t : ℝ≥0, t ≤ 1 → StrictMono (fun i : Fin 2 =>
        ε / s * ((i : ℕ) : ℝ) + lemma43Row v a (Sum.inl i) f t +
          ![-(a 0) / s, a 1 / s] i * (t : ℝ))
      intro t ht
      have htI : (-(t : ℝ)) ∈ Icc (-1 : ℝ) 1 :=
        ⟨by have : (t : ℝ) ≤ 1 := by exact_mod_cast ht
            linarith, by have := t.2; linarith⟩
      have hlt := mul_lt_mul_of_pos_left (h1 _ htI) hu
      apply lemma43_strictMono_fin2
      rw [r0, r1]
      simp only [ContinuousMap.neg_apply, negHalf_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        div_eq_mul_inv, ← hs_def]
      linarith
    · change ∀ t : ℝ≥0, t ≤ 1 → StrictMono (fun i : Fin 3 =>
        ε / s * ((i : ℕ) : ℝ) + lemma43Row v a (Sum.inr i) f t +
          ![a 2 / s, a 1 / s, -(a 0) / s] i * (t : ℝ))
      intro t ht
      have htI : (t : ℝ) ∈ Icc (-1 : ℝ) 1 :=
        ⟨by have := t.2; linarith, by exact_mod_cast ht⟩
      have htI' : (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
      have hlt1 := mul_lt_mul_of_pos_left (h1 _ htI) hu
      have hlt2 := mul_lt_mul_of_pos_left (h2 _ htI') hu
      apply lemma43_strictMono_fin3
      · rw [r2, r3]
        simp only [posHalf_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
          Fin.val_one, Nat.cast_zero, Nat.cast_one, div_eq_mul_inv, ← hs_def]
        linarith
      · rw [r3, r4]
        simp only [ContinuousMap.neg_apply, posHalf_apply, Matrix.cons_val_one,
          Matrix.cons_val_two, Fin.val_one, Fin.val_two, Nat.cast_one, Nat.cast_ofNat,
          div_eq_mul_inv, ← hs_def, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Matrix.cons_val_succ, Matrix.cons_val_zero]
        linarith
  -- Independence of the two chamber blocks.
  have hprod := (measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 3 =>
    (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ)))).measure_preimage
    (hA2.prod hA3).nullMeasurableSet
  calc Q {f | (∀ x ∈ Icc (-1 : ℝ) 1, f 0 x + f 1 x < ε) ∧ ∀ x ∈ Icc (0 : ℝ) 1, f 2 x - f 1 x < ε}
      ≤ Q (J ⁻¹' (e ⁻¹' (A2 ×ˢ A3))) := measure_mono hsub
    _ = (Measure.pi fun _ : Fin 2 ⊕ Fin 3 =>
          (PathLaws.DL.standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) (e ⁻¹' (A2 ×ˢ A3)) := by
        rw [← hJ.map_eq, Measure.map_apply_of_aemeasurable hJ.aemeasurable hT]
    _ = _ := by
        rw [hprod, Measure.prod_prod]
        rfl

private theorem lemma43_abs_le {s D c x : ℝ} (hs : 0 < s) (hx : x * s = c) (hc : |c| ≤ D + 2) :
    |x| ≤ (D + 2) / s := by
  have hx' : x = c / s := by
    rw [← hx]
    field_simp
  rw [hx', abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right hc hs.le

/-- **[DZ, Lemma 4.3].** For independent two-sided Brownian motions `X, Y, Z` with common
diffusion `v > 0` and drifts in `[-D, D]`,
`P[X + Y < ε on [-1, 1], Z - Y < ε on [0, 1]] < C ε⁴ D⁴` for all `D > 1`, `0 < ε < 1`;
the constant `C` depends only on `v`. -/
theorem dz_lemma_4_3 {v : ℝ≥0} (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y Z : Ω → C(ℝ, ℝ)) (aX aY aZ D ε : ℝ),
      1 < D → 0 < ε → ε < 1 → |aX| ≤ D → |aY| ≤ D → |aZ| ≤ D →
      HasLaw X (brownianLaw v aX : Measure C(ℝ, ℝ)) P →
      HasLaw Y (brownianLaw v aY : Measure C(ℝ, ℝ)) P →
      HasLaw Z (brownianLaw v aZ : Measure C(ℝ, ℝ)) P →
      iIndepFun ![X, Y, Z] P →
      P.real {ω | (∀ x ∈ Icc (-1 : ℝ) 1, X ω x + Y ω x < ε) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, Z ω x - Y ω x < ε} < C * ε ^ 4 * D ^ 4 := by
  obtain ⟨K2, hK2, h2⟩ := rowLaw_equispaced_survival_le 2
  obtain ⟨K3, hK3, h3⟩ := rowLaw_equispaced_survival_le 3
  have hd2 : chamberDegree 2 = 1 := by decide
  have hd3 : chamberDegree 3 = 3 := by decide
  rw [hd2] at h2
  rw [hd3] at h3
  set s := Real.sqrt (v : ℝ) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hv)
  set C0 := K2 * K3 * (1 + 3 / s) ^ 4 / s ^ 4 with hC0_def
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨C0 + 1, by linarith, ?_⟩
  intro Ω _ P _ X Y Z aX aY aZ D ε hD hε hε1 haX haY haZ hX hY hZ hind
  let a : Fin 3 → ℝ := ![aX, aY, aZ]
  let μ : Fin 3 → Measure C(ℝ, ℝ) := fun i => (brownianLaw v (a i) : Measure C(ℝ, ℝ))
  have hlaw (i : Fin 3) : HasLaw (![X, Y, Z] i) (μ i) P := by
    fin_cases i
    · exact hX
    · exact hY
    · exact hZ
  have hJ := iIndepFun.hasLaw_pi hlaw hind
  let S : Set (Fin 3 → C(ℝ, ℝ)) := {f | (∀ x ∈ Icc (-1 : ℝ) 1, f 0 x + f 1 x < ε) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, f 2 x - f 1 x < ε}
  have hset : {ω | (∀ x ∈ Icc (-1 : ℝ) 1, X ω x + Y ω x < ε) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, Z ω x - Y ω x < ε} = (fun ω i => ![X, Y, Z] i ω) ⁻¹' S := rfl
  have hle : P ((fun ω i => ![X, Y, Z] i ω) ⁻¹' S) ≤ Measure.pi μ S := by
    have h := Measure.le_map_apply hJ.aemeasurable S
    rwa [hJ.map_eq] at h
  have hcan := pi_brownianLaw_lemma43_le hv a ε
  rw [← hs_def] at hcan
  -- Chamber bounds with the common drift envelope `R = (D + 2) / √v`.
  set R := (D + 2) / s with hR_def
  have hR : 0 ≤ R := div_nonneg (by linarith) hs.le
  have hε' : 0 < ε / s := div_pos hε hs
  have hb2 := h2 (ε / s) R ![-(a 0) / s, a 1 / s] hε' hR (by
    intro i
    fin_cases i
    · refine lemma43_abs_le hs (c := -aX) ?_ (by rw [abs_neg]; linarith)
      simp [a]
      field_simp
    · refine lemma43_abs_le hs (c := aY + ε) ?_
        (by have := abs_add_le aY ε; rw [abs_of_pos hε] at this; linarith)
      simp [a]
      field_simp)
  have hb3 := h3 (ε / s) R ![a 2 / s, a 1 / s, -(a 0) / s] hε' hR (by
    intro i
    fin_cases i
    · refine lemma43_abs_le hs (c := aZ) ?_ (by linarith)
      simp [a]
      field_simp
    · refine lemma43_abs_le hs (c := aY + ε) ?_
        (by have := abs_add_le aY ε; rw [abs_of_pos hε] at this; linarith)
      simp [a]
      field_simp
    · refine lemma43_abs_le hs (c := -aX + 2 * ε) ?_
        (by have := abs_add_le (-aX) (2 * ε)
            rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)] at this
            linarith)
      simp [a]
      field_simp)
  have hfin : ENNReal.ofReal (K2 * (ε / s) ^ 1 * (1 + R) ^ 1) *
      ENNReal.ofReal (K3 * (ε / s) ^ 3 * (1 + R) ^ 3) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hmain : P.real ((fun ω i => ![X, Y, Z] i ω) ⁻¹' S) ≤
      K2 * (ε / s) ^ 1 * (1 + R) ^ 1 * (K3 * (ε / s) ^ 3 * (1 + R) ^ 3) := by
    have htot := hle.trans (hcan.trans (mul_le_mul' hb2 hb3))
    have := ENNReal.toReal_mono hfin htot
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at this
  -- Absorb the drift envelope into `D⁴`.
  have h1R : 1 + R ≤ D * (1 + 3 / s) := by
    rw [hR_def, mul_add, mul_one, mul_div_assoc']
    have : (D + 2) / s ≤ 3 * D / s := div_le_div_of_nonneg_right (by linarith) hs.le
    rw [show D * 3 = 3 * D by ring]
    linarith
  have h1R4 : (1 + R) ^ 4 ≤ (D * (1 + 3 / s)) ^ 4 := pow_le_pow_left₀ (by linarith) h1R 4
  have hpos : 0 < ε ^ 4 * D ^ 4 := by positivity
  rw [hset]
  calc P.real ((fun ω i => ![X, Y, Z] i ω) ⁻¹' S)
      ≤ K2 * (ε / s) ^ 1 * (1 + R) ^ 1 * (K3 * (ε / s) ^ 3 * (1 + R) ^ 3) := hmain
    _ = K2 * K3 * ε ^ 4 / s ^ 4 * (1 + R) ^ 4 := by
        field_simp
    _ ≤ K2 * K3 * ε ^ 4 / s ^ 4 * (D * (1 + 3 / s)) ^ 4 :=
        mul_le_mul_of_nonneg_left h1R4 (by positivity)
    _ = C0 * ε ^ 4 * D ^ 4 := by
        rw [hC0_def]
        field_simp
    _ < (C0 + 1) * ε ^ 4 * D ^ 4 := by linarith

end KPZIdentification.DZ.Brownian
