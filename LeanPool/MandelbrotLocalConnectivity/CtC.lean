/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtB

/-!
# The count of the escaping leaves: conclusion

`notes-review/AL-average.md`, section 3.

* `Cover.mass_long_le` (Proposition 3.10): the leaves that are not rejected and reach `m` disks
  other than the start.
* `Base.Esc`: the leaves whose last segment does not end at an island. `Base.esc_sub`: each is
  rejected or long.
* **`esc_mass_le`**: their mass is at most `δ p w + C (p + W_out)`, with `C` chosen before `p`,
  `w` and the map.
* **`esc_small`**: at most `δ p K` for `w = 2K`, `W_out ≤ K` and `p`, `K` large.
-/

@[expose] public section

open Set MeasureTheory ENNReal
open scoped Finset
open MLC.Walks

noncomputable section
namespace MLC.Ct

/-- The additive constant of Proposition 3.10. It depends on `m`, `d`, `τ`, the last cutoff and
on the universal function `T` of surface topology, and on nothing else. -/
def C310 (d τ : ℕ) (T : ℕ → ℕ → ℕ → ℕ) (m : ℕ) (a : ℝ) : ℝ := 20 * bundleBound d τ T m a + 40 * d

namespace Cover
variable {p : ℕ} [NeZero p] {τ d : ℕ} {κ w Wout Cerr : ℝ} {B : Base p τ d κ w Wout Cerr}
  {T : ℕ → ℕ → ℕ → ℕ} (C : Cover B T)

lemma measurableSet_bundle (m : ℕ) (a : ℕ → ℝ) (b : C.Label m) :
    MeasurableSet {ℓ | ℓ ∈ C.LongU m a ∧ C.label m ℓ = b} := by
  have h := C.meas_label m a b.1 b.2.1 b.2.2.1 b.2.2.2
  refine (congrArg MeasurableSet (Set.ext fun ℓ => ?_)).mp h
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [Set.mem_ofPred_eq, label, Prod.mk.injEq, funext_iff, LongU]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun j => (h3 j).1, fun j => (h3 j).2.1, fun j => (h3 j).2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun j => ⟨h3 j, h4 j, h5 j⟩⟩

lemma μu_singleton (ℓ : C.Up) : C.μu {ℓ} = 0 := by
  have : ({ℓ} : Set C.Up) = {ℓ.1} ×ˢ {ℓ.2} := by
    ext x; simp [Prod.ext_iff]
  rw [this, μu, Measure.prod_prod, B.noatom, zero_mul]

/-- The flanked paths. The others that reach `m` islands have mass at most `20` per bundle. -/
theorem exists_flanked {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    ∃ F : Set C.Up, MeasurableSet F ∧ (∀ f ∈ F, C.Flanked m a f) ∧
      C.μu (C.LongU m a \ F) ≤ (20 * (p * C.e * bundleBound d τ T m (a m)) : ℕ) := by
  obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 (C.encard_label_all_le ha hanti)
  have h := fun b : C.Label m => exists_buffers C.μu C.μu_singleton (C.measurableSet_bundle m a b)
    C.coord_meas (fun ℓ hℓ ℓ' hℓ' he => by
      have h1 := C.same_of_label (hℓ.2.trans hℓ'.2.symm)
      exact C.coord_inj m a ℓ ℓ' hℓ.1 hℓ'.1 hm h1.1 (h1.2 1 le_rfl hm).2.1 he)
  choose F hFs hFm hFμ hF using h
  refine ⟨⋃ b ∈ hfin.toFinset, F b, Finset.measurableSet_biUnion _ fun b _ => hFm b, ?_, ?_⟩
  · intro f hf
    obtain ⟨b, -, hfb⟩ := mem_iUnion₂.1 hf
    obtain ⟨h1, h2⟩ := hFs b hfb
    obtain ⟨L₁, L₂, s1, s2, r⟩ := hF b f hfb
    subst h2
    exact ⟨h1, L₁, L₂, s1, s2, r⟩
  · have hsub : C.LongU m a \ (⋃ b ∈ hfin.toFinset, F b) ⊆
        ⋃ b ∈ hfin.toFinset, ({ℓ | ℓ ∈ C.LongU m a ∧ C.label m ℓ = b} \ F b) := by
      rintro ℓ ⟨hℓ, hn⟩
      have hb : C.label m ℓ ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨ℓ, hℓ, rfl⟩
      exact mem_iUnion₂.2 ⟨_, hb, ⟨hℓ, rfl⟩, fun hf => hn (mem_iUnion₂.2 ⟨_, hb, hf⟩)⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 20 fun b _ => hFμ b).trans ?_
    rw [← Set.ncard_eq_toFinset_card _ hfin, nsmul_eq_mul]
    push_cast
    rw [mul_comm (20 : ℝ≥0∞)]
    gcongr
    exact_mod_cast hcard

/-- Area of the pullback of a metric to a set that meets every fibre at most `n` times. -/
lemma area_pullback_le {n : ℕ} {S : Set C.Sg} (hS : MeasurableSet S)
    (hn : ∀ y, (S ∩ C.G ⁻¹' {y}).encard ≤ n) {ρ : C.Us → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ z in S, ρ (C.G z) ^ 2 ∂C.AS ≤ n * ∫⁻ y, ρ y ^ 2 ∂C.AU := by
  classical
  have h1 : Measure.map C.G (C.AS.restrict S) ≤ (n : ℝ≥0∞) • C.AU := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply C.G_meas hA, Measure.restrict_apply (C.G_meas hA),
      C.area_eq _ ((C.G_meas hA).inter hS), smul_apply, smul_eq_mul, ← setLIntegral_const,
      ← lintegral_indicator hA]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      have h2 := (encard_le_encard (show C.G ⁻¹' A ∩ S ∩ C.G ⁻¹' {y} ⊆ S ∩ C.G ⁻¹' {y} from
        fun z hz => ⟨hz.1.2, hz.2⟩)).trans (hn y)
      have h3 := ENat.toENNReal_le.2 h2
      simpa using h3
    · have : C.G ⁻¹' A ∩ S ∩ C.G ⁻¹' {y} = ∅ := eq_empty_of_forall_notMem fun z hz =>
        hy (by have := hz.2; rw [mem_preimage, mem_singleton_iff] at this; rw [← this]; exact
            hz.1.1)
      rw [this]; simp
  calc _ = ∫⁻ y, ρ y ^ 2 ∂(Measure.map C.G (C.AS.restrict S)) := by
        rw [lintegral_map (hρ.pow_const 2) C.G_meas]
    _ ≤ ∫⁻ y, ρ y ^ 2 ∂((n : ℝ≥0∞) • C.AU) := lintegral_mono' h1 le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- The metric on the base: area at most `2 ‖X^h‖ + 18 p`. -/
lemma exists_base_metric : ∃ ρ : C.Us → ℝ≥0∞, Measurable ρ ∧
    ∫⁻ y, ρ y ^ 2 ∂C.AU ≤ ENNReal.ofReal (p * κ * w + 18 * p) ∧
    ∀ ℓ n α, n < B.slen ℓ.1 → B.proj (B.seg ℓ.1 n) = some α →
      1 ≤ C.uflow.len (ρ ∘ C.G) ℓ (B.piece ℓ.1 n) := by
  choose r hr hA hl using C.utest
  refine ⟨fun y => ⨆ α, r α y, Measurable.iSup hr, ?_, fun ℓ n α hn hα => (hl α ℓ n hn hα).trans ?_⟩
  · calc _ ≤ ∫⁻ y, ∑ α, r α y ^ 2 ∂C.AU := by
          refine lintegral_mono fun y => ?_
          rcases isEmpty_or_nonempty B.Arc with h | h
          · simp
          · obtain ⟨α, h1⟩ := exists_eq_ciSup_of_finite (f := fun α => r α y)
            dsimp only
            rw [← h1]
            exact Finset.single_le_sum (f := fun α => r α y ^ 2) (fun _ _ => bot_le)
                (Finset.mem_univ α)
      _ = ∑ α, ∫⁻ y, r α y ^ 2 ∂C.AU := lintegral_finsetSum _ fun α _ => (hr α).pow_const 2
      _ ≤ ∑ α, ENNReal.ofReal (B.X α + 3) := Finset.sum_le_sum fun α _ => hA α
      _ = ENNReal.ofReal (∑ α, (B.X α + 3)) :=
          (ENNReal.ofReal_sum_of_nonneg fun α _ => by linarith [B.X_nonneg α]).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := B.horiz_le
          have h2 : (Fintype.card B.Arc : ℝ) ≤ 6 * p := by exact_mod_cast B.card_arc
          rw [Arcs.horiz] at h1
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          linarith
  · exact C.uflow.len_mono fun z => le_iSup (fun α => r α (C.G z)) α

/-- The flanked paths have mass at most `2 κ d e (p κ w + 18 p) / m` upstairs. -/
theorem mass_flanked_le {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} (hanti : Antitone a)
    {F : Set C.Up} (hFm : MeasurableSet F) (hF : ∀ f ∈ F, C.Flanked m a f) :
    C.μu F ≤ ENNReal.ofReal (2 * κ * d * C.e * (p * κ * w + 18 * p) / m) := by
  classical
  have hκ : 0 ≤ κ := zero_le_one.trans B.κ_ge
  obtain ⟨ρ, hρ, hA, hl⟩ := C.exists_base_metric
  let E : ℕ → Set (C.Up × ℝ) := fun k => {z | z.1 ∈ F ∧ z.2 ∈ B.piece z.1.1 (C.term k z.1)}
  have hterm : ∀ {f}, f ∈ F → ∀ k, 1 ≤ k → k ≤ m → C.term k f < hit (C.uvis f) m :=
      fun hf k h1 h2 => by
    have hr := C.reach_up (hF _ hf).1
    have h3 := hit_pos h1 (hr.imp fun n (hn : m + 1 ≤ _) => (show k + 1 ≤ m + 1 by omega).trans hn)
    have h4 : hit (C.uvis _) k ≤ hit (C.uvis _) m :=
      hit_le ((show k + 1 ≤ m + 1 by omega).trans (le_card_hit hr))
    unfold term; omega
  have hlen : ∀ {f}, f ∈ F → ∀ k, 1 ≤ k → k ≤ m → C.term k f < B.slen f.1 := fun hf k h1 h2 =>
    (hterm hf k h1 h2).trans_le (C.hit_up_le_len (hF _ hf).1)
  have hE : ∀ k, 1 ≤ k → k ≤ m → MeasurableSet (C.uflow.pos '' E k) := by
    intro k h1 h2
    have := C.borelLeaf
    refine MeasurableSet.image_of_measurable_injOn ?_ C.uflow.pos_meas (C.uinj.mono ?_)
    · refine (congrArg MeasurableSet (Set.ext fun z => ?_)).mp
        ((C.meas_term m a k h1 h2).inter (hFm.preimage measurable_fst))
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨h4, h3.2⟩
      · rintro ⟨h3, h4⟩; exact ⟨⟨(hF _ h3).1, h4⟩, h3⟩
    · rintro z ⟨h3, h4⟩; exact C.piece_udom _ _ (hlen h3 k h1 h2) h4
  set U := ⋃ k ∈ Finset.Icc 1 m, C.uflow.pos '' E k
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun k hk =>
    hE k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
  let ρs : C.Sg → ℝ≥0∞ := U.indicator (ρ ∘ C.G)
  have hρs : Measurable ρs := (hρ.comp C.G_meas).indicator hU
  have harea : ∫⁻ z, ρs z ^ 2 ∂C.AS ≤ m * ((2 * (d * C.e) : ℕ) * ENNReal.ofReal (p * κ * w + 18 *
      p)) := by
    calc _ = ∫⁻ z in U, ρ (C.G z) ^ 2 ∂C.AS := by
          rw [← lintegral_indicator hU]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ U <;> simp [ρs, hz]
      _ ≤ ∑ k ∈ Finset.Icc 1 m, ∫⁻ z in C.uflow.pos '' E k, ρ (C.G z) ^ 2 ∂C.AS :=
          lintegral_biUnion_le' _ _ _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 m, ((2 * (d * C.e) : ℕ) * ENNReal.ofReal (p * κ * w + 18 * p)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
          refine (C.area_pullback_le (hE k h1 h2) (fun y => ?_) hρ).trans (by gcongr)
          refine (encard_le_encard (inter_subset_inter_left _ ?_)).trans (C.multiplicity (a := a)
              h1 h2 y)
          rintro _ ⟨⟨f, t⟩, ⟨h3, h4⟩, rfl⟩
          exact ⟨f, hF f h3, t, h4, rfl⟩
      _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hlong : ∀ f ∈ F, (m : ℝ≥0∞) ≤ C.uflow.len ρs f (Ioo 0 1) := by
    intro f hf
    have hinj : ∀ k ∈ Finset.Icc 1 m, ∀ k' ∈ Finset.Icc 1 m, k ≠ k' → C.term k f ≠ C.term k' f := by
      have hr := C.reach_up (hF _ hf).1
      have : ∀ k k', 1 ≤ k → k < k' → k' ≤ m → C.term k f ≠ C.term k' f := fun k k' h1 h2 h3 => by
        have h4 := hit_lt_hit h2 (hr.imp fun n (hn : m + 1 ≤ _) => (show k' + 1 ≤ m + 1 by
            omega).trans hn)
        have h5 := hit_pos h1 (hr.imp fun n (hn : m + 1 ≤ _) => (show k + 1 ≤ m + 1 by
            omega).trans hn)
        unfold term; omega
      intro k hk k' hk' hne
      rw [Finset.mem_Icc] at hk hk'
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact this k k' hk.1 h hk'.2
      · exact (this k' k hk'.1 h hk.2).symm
    calc (m : ℝ≥0∞) = ∑ _k ∈ Finset.Icc 1 m, 1 := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 m, C.uflow.len ρs f (B.piece f.1 (C.term k f)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
          obtain ⟨α, hα, -⟩ := C.allowed_up hanti (hF f hf).1 (hterm hf k h1 h2)
          rw [C.useg_down f _ (hlen hf k h1 h2)] at hα
          refine (hl f _ α (hlen hf k h1 h2) hα).trans (setLIntegral_mono' (B.piece_meas _ _)
              fun t ht => ?_)
          have : C.uflow.pos (f, t) ∈ U := mem_iUnion₂.2 ⟨k, hk, (f, t), ⟨hf, ht⟩, rfl⟩
          simp only [ρs, indicator_of_mem this]; exact le_rfl
      _ ≤ _ := C.uflow.sum_len_le _ (fun k _ => B.piece_meas _ _)
          (fun k hk k' hk' hne => B.piece_disj f.1 _ _
            (hlen hf k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2)
            (hlen hf k' (Finset.mem_Icc.1 hk').1 (Finset.mem_Icc.1 hk').2) (hinj k hk k' hk' hne))
          fun k _ => B.piece_sub _ _
  have hmain := C.uflow.length_area hρs hlong
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hw := B.w_pos
  have hX : (0 : ℝ) ≤ p * κ * w + 18 * p := by positivity
  -- divide by `m ^ 2`
  have h1 : ENNReal.ofReal (m ^ 2) * C.μu F ≤
      ENNReal.ofReal (m ^ 2) * ENNReal.ofReal (2 * κ * d * C.e * (p * κ * w + 18 * p) / m) := by
    calc _ = (m : ℝ≥0∞) ^ 2 * C.μu F := by
          rw [ENNReal.ofReal_pow hm0.le, ENNReal.ofReal_natCast]
      _ ≤ _ := hmain.trans (mul_le_mul_right harea _)
      _ = ENNReal.ofReal (κ * (m * ((2 * (d * C.e) : ℕ) * (p * κ * w + 18 * p)))) := by
          rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_mul hm0.le, ENNReal.ofReal_mul
              (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; field_simp
  exact (ENNReal.mul_le_mul_iff_right (by simpa using (by omega : m ≠ 0)) ENNReal.ofReal_ne_top).1
      h1

include C in
/-- **Proposition 3.10.** The leaves that are not rejected and reach `m` distinct disks other than
the start
have mass at most `4 κ d p w / m + C p`, where `C = C310 d τ T m (a m)` does not depend on `p`,
`w` or the map. -/
theorem mass_long_le {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    B.μ.real (B.Long m a) ≤ 4 * κ * d * (p * w) / m + C310 d τ T m (a m) * p := by
  classical
  obtain ⟨F, hFm, hF, hrest⟩ := C.exists_flanked hm ha hanti
  have h1 := C.mass_flanked_le hm hanti hFm hF
  have hκ1 := B.κ_ge
  have hκ2 := B.κ_le
  have hw := B.w_pos
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : (0 : ℝ) < C.e := by exact_mod_cast C.e_pos
  have hY : (0 : ℝ) ≤ 2 * κ * d * C.e * (p * κ * w + 18 * p) / m := by positivity
  have hprod : C.μu (C.LongU m a) = B.μ (B.Long m a) * C.e := by
    have : C.LongU m a = B.Long m a ×ˢ univ := by ext z; simp [LongU]
    rw [this, μu, Measure.prod_prod, Measure.count_univ]; simp
  have h2 : C.μu (C.LongU m a) ≤ ENNReal.ofReal (20 * (p * C.e * bundleBound d τ T m (a m)) +
      2 * κ * d * C.e * (p * κ * w + 18 * p) / m) := by
    calc _ ≤ C.μu (C.LongU m a \ F) + C.μu F :=
          (measure_mono (fun z hz => by
            by_cases h : z ∈ F
            · exact Or.inr h
            · exact Or.inl ⟨hz, h⟩)).trans (measure_union_le _ _)
      _ ≤ _ := add_le_add hrest h1
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) hY, ← ENNReal.ofReal_natCast]
          push_cast; rfl
  rw [hprod] at h2
  have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h3
  change B.μ.real (B.Long m a) * C.e ≤ _ at h3
  have h4 : B.μ.real (B.Long m a) ≤ 20 * p * bundleBound d τ T m (a m) + 2 * κ * d * (p * κ * w +
      18 * p) / m := by
    refine le_of_mul_le_mul_right (h3.trans (le_of_eq ?_)) he
    field_simp
  refine h4.trans ?_
  have hd : (0 : ℝ) < d := by exact_mod_cast B.d_pos
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h5 : 2 * κ * d * (p * κ * w + 18 * p) / m =
      (2 * κ * κ) * (d * (p * w)) / m + (36 * κ) * (d * p) / m := by ring
  have h6 : (2 * κ * κ) * (d * (p * w)) / m ≤ 4 * κ * d * (p * w) / m := by
    have : (2 * κ * κ) * (d * (p * w)) ≤ 4 * κ * d * (p * w) := by
      have h7 : (0 : ℝ) ≤ d * (p * w) := by positivity
      nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ 4 * κ - 2 * κ * κ) h7]
    gcongr
  have h7 : (36 * κ) * (d * p) / m ≤ 40 * d * p := by
    have h8 : (0 : ℝ) ≤ d * p := by positivity
    calc _ ≤ (36 * κ) * (d * p) := div_le_self (by positivity) hm0
      _ ≤ _ := by nlinarith
  rw [h5, C310]; nlinarith

end Cover

/-! ## The escaping leaves -/

namespace Base
variable {p : ℕ} [NeZero p] {τ d : ℕ} {κ w Wout Cerr : ℝ} (B : Base p τ d κ w Wout Cerr)

/-- The escaping leaves: the last segment does not end at an island. -/
def Esc : Set B.Leaf := {ℓ | B.sTgt (B.seg ℓ (B.slen ℓ - 1)) = none}

/-- An escaping leaf is rejected or long, because its last segment is not allowed. -/
lemma esc_sub (m : ℕ) (a : ℕ → ℝ) : B.Esc ⊆ B.Rejected m a ∪ B.Long m a := by
  classical
  intro ℓ hℓ
  by_cases h1 : ℓ ∈ B.Rejected m a
  · exact .inl h1
  by_cases h2 : ℓ ∈ B.Reaches m
  · exact .inr ⟨h1, h2⟩
  refine .inl ⟨B.slen ℓ - 1, Nat.sub_lt (B.slen_pos ℓ) one_pos, ?_, ?_⟩
  · by_contra h3; exact h2 ⟨B.slen ℓ - 1, Nat.sub_le _ _, by omega⟩
  · rintro ⟨α, h3, -⟩
    obtain ⟨Y, h4, -⟩ := B.proj_tgt _ α h3
    have h5 : B.sTgt (B.seg ℓ (B.slen ℓ - 1)) = none := hℓ
    rw [h5] at h4; exact absurd h4 (by simp)

end Base

/--
**The mass of the escaping leaves.** The constant is chosen before `p`, `w`, `W_out` and the map.
-/
theorem esc_mass_le (τ d : ℕ) (T : ℕ → ℕ → ℕ → ℕ) {Cerr : ℝ} (hCerr : 0 ≤ Cerr) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C₀ : ℝ,
      0 < C₀ ∧
        ∀ (p : ℕ) [NeZero p] (κ w Wout : ℝ) (B : Base p τ d κ w Wout Cerr) (_ : Cover B T),
          B.μ.real B.Esc ≤ δ * (p * w) + C₀ * (p + Wout) :=
  by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · exact ⟨1, one_pos, fun p _ κ w Wout B _ => absurd B.d_pos (lt_irrefl _)⟩
  have hd : (0 : ℝ) < d := by exact_mod_cast hd0
  have hη : 0 < δ / 2 := by positivity
  obtain ⟨m, hmη⟩ := exists_nat_ge (5 * d / (δ / 2))
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmη
  have hm : 1 ≤ m := by exact_mod_cast hm0
  obtain ⟨a, -, ha, hanti, hcut⟩ := Amp.exists_cutoffs hη hd hm0
  set K₀ := ∑ s ∈ Finset.Icc 1 m, 2 * (d : ℝ) * Base.Mn d a s * (Cerr + 14)
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun s _ => by positivity
  have hC310 : 0 ≤ C310 d τ T m (a m) := by rw [C310]; positivity
  refine ⟨K₀ + C310 d τ T m (a m) + 1, by positivity, fun p _ κ w Wout B C => ?_⟩
  have hκ1 := B.κ_ge
  have hκ2 := B.κ_le
  have hw := B.w_pos
  have hW : 0 ≤ Wout := (Finset.sum_nonneg fun i _ => B.V_nonneg i).trans B.vert
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h3 := B.mass_rejected_le' hm hCerr ha hanti hcut
  have h4 := C.mass_long_le hm ha hanti
  have h5 : 4 * κ * d * (p * w) / m ≤ δ / 2 * (p * w) :=
    by
    rw [div_le_iff₀ hm0]
    have h6 : 5 * (d : ℝ) ≤ m * (δ / 2) := (div_le_iff₀ hη).1 hmη
    have h7 : 4 * κ * d ≤ δ / 2 * m := by nlinarith
    calc
      _ ≤ (δ / 2 * m) * (p * w) := by gcongr
      _ = _ := by ring
  have h6 : B.μ.real B.Esc ≤ B.μ.real (B.Rejected m a) + B.μ.real (B.Long m a) :=
    (measureReal_mono (B.esc_sub m a) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h9 : C310 d τ T m (a m) * p ≤ C310 d τ T m (a m) * (p + Wout) := by gcongr; linarith
  have h11 :
    (K₀ + C310 d τ T m (a m) + 1) * (p + Wout) =
      K₀ * (p + Wout) + C310 d τ T m (a m) * (p + Wout) + (p + Wout) :=
    by ring
  rw [h11]; linarith

/-- **The escaping leaves in (AL)**: `w = 2K`, `W_out ≤ K`. -/
theorem esc_small (τ d : ℕ) (T : ℕ → ℕ → ℕ → ℕ) {Cerr : ℝ} (hCerr : 0 ≤ Cerr) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ A₀ : ℝ,
      0 < A₀ ∧
        ∀ (p : ℕ) [NeZero p] (κ K Wout : ℝ) (B : Base p τ d κ (2 * K) Wout Cerr)
          (_ : Cover B T), A₀ ≤ p → A₀ ≤ K → Wout ≤ K → B.μ.real B.Esc ≤ δ * (p * K) :=
  by
  obtain ⟨C₀, h0, h⟩ := esc_mass_le τ d T hCerr (δ := δ / 4) (by positivity)
  refine
    ⟨4 * C₀ / δ, by positivity, fun p _ κ K Wout B C h1 h2 h3 =>
      (h p κ (2 * K) Wout B C).trans ?_⟩
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hK : 0 < K := lt_of_lt_of_le (by positivity) h2
  have e1 : 4 * C₀ ≤ p * δ := (div_le_iff₀ hδ).1 h1
  have e2 : 4 * C₀ ≤ K * δ := (div_le_iff₀ hδ).1 h2
  have e3 : C₀ * (p + Wout) ≤ C₀ * p + C₀ * K := by nlinarith
  have e4 := mul_le_mul_of_nonneg_right e1 hK.le
  have e5 := mul_le_mul_of_nonneg_right e2 hp
  nlinarith

end MLC.Ct
