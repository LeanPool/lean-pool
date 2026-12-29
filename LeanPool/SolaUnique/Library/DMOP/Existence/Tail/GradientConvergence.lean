/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Almost-everywhere convergence of gradients

Testing differences of energy equations gives a bound for the monotonicity
defect. Strict monotonicity gives an almost-everywhere convergent subsequence
of the gradients.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

/-- Testing the difference of two energy equations `-div a(x, Dw) = F - div g` and
`-div a(x, Dw') = F' - div g` with `T_ε(w - w')` by the zero-trace truncation theorem and its
gradient formula: the `g` terms cancel, and the
monotonicity defect on `{|w - w'| < ε}` is integrable with integral at most
`ε (‖F‖₁ + ‖F'‖₁)`. -/
theorem DE1_trunc_defect_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {F F' : (Fin n → ℝ) → ℝ}
    (hF : Integrable F (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hF' : Integrable F' (volume.restrict (Ω : Set (Fin n → ℝ))))
    {w w' : SobolevSpace Ω p} (hw : w ∈ zeroTraceSubspace Ω p)
    (hw' : w' ∈ zeroTraceSubspace Ω p)
    (heq : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), F x * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    (heq' : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w'.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w'.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), F' x * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => {x | |w.value x - w'.value x| < ε}.indicator (fun x =>
        dot (a x (WithLp.ofLp (w.grad x)) - a x (WithLp.ofLp (w'.grad x)))
          (WithLp.ofLp (w.grad x) - WithLp.ofLp (w'.grad x))) x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), {x | |w.value x - w'.value x| < ε}.indicator (fun x =>
        dot (a x (WithLp.ofLp (w.grad x)) - a x (WithLp.ofLp (w'.grad x)))
          (WithLp.ofLp (w.grad x) - WithLp.ofLp (w'.grad x))) x ≤
        ε * ((∫ x in (Ω : Set (Fin n → ℝ)), |F x|) + ∫ x in (Ω : Set (Fin n → ℝ)), |F' x|) := by
  have hd : w - w' ∈ zeroTraceSubspace Ω p := Submodule.sub_mem _ hw hw'
  obtain ⟨T, -, hT⟩ := continuous_truncW (Ω := Ω) (r := p) ε hε
  have hz := truncW_mem_zero ε hε hd (hT (w - w'))
  obtain ⟨hzv, hzg⟩ := hT (w - w')
  have hdv : ⇑(w - w').value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => w.value x - w'.value x := Lp.coeFn_sub w.value w'.value
  have hdg : ⇑(w - w').grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => w.grad x - w'.grad x := Lp.coeFn_sub w.grad w'.grad
  obtain ⟨i1, e1⟩ := heq _ hz
  obtain ⟨i2, e2⟩ := heq' _ hz
  have hpt : (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp ((T (w - w')).grad x)) -
        dot (a x (WithLp.ofLp (w'.grad x))) (WithLp.ofLp ((T (w - w')).grad x)))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => {x | |w.value x - w'.value x| < ε}.indicator (fun x =>
        dot (a x (WithLp.ofLp (w.grad x)) - a x (WithLp.ofLp (w'.grad x)))
          (WithLp.ofLp (w.grad x) - WithLp.ofLp (w'.grad x))) x := by
    filter_upwards [hzg, hdv, hdg] with x h1 h2 h3
    rw [h1, h2, ← dot_sub_left]
    by_cases hx : |w.value x - w'.value x| < ε
    · simp only [hx, ↓reduceIte]
      rw [Set.indicator_of_mem (show x ∈ {x | |w.value x - w'.value x| < ε} from hx),
        h3, WithLp.ofLp_sub]
    · simp only [hx, ↓reduceIte]
      rw [Set.indicator_of_notMem
        (show x ∉ {x | |w.value x - w'.value x| < ε} from hx), WithLp.ofLp_zero]
      simp [dot]
  have hzb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |(T (w - w')).value x| ≤ ε := by
    filter_upwards [hzv] with x hx
    rw [hx]
    exact (abs_trunc_le_both ε hε _).2
  have hbound : ∀ {G : (Fin n → ℝ) → ℝ}, Integrable G (volume.restrict (Ω : Set (Fin n → ℝ))) →
      |∫ x in (Ω : Set (Fin n → ℝ)), G x * (T (w - w')).value x| ≤
        ε * ∫ x in (Ω : Set (Fin n → ℝ)), |G x| := by
    intro G hG
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hG.abs.const_mul ε) ?_
    filter_upwards [hzb] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm ε]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  refine ⟨(i1.sub i2).congr hpt, ?_⟩
  rw [← integral_congr_ae hpt, integral_sub i1 i2, e1, e2]
  have h1 := hbound hF
  have h2 := hbound hF'
  have h3 := le_abs_self ((∫ x in (Ω : Set (Fin n → ℝ)), F x * (T (w - w')).value x) -
    ∫ x in (Ω : Set (Fin n → ℝ)), F' x * (T (w - w')).value x)
  have h4 := abs_sub ((∫ x in (Ω : Set (Fin n → ℝ)), F x * (T (w - w')).value x))
    (∫ x in (Ω : Set (Fin n → ℝ)), F' x * (T (w - w')).value x)
  linarith

/-- The frozen length is continuous. -/
theorem DE1_continuous_len {n : ℕ} : Continuous fun ξ : Fin n → ℝ => len ξ := by
  unfold len dot
  fun_prop

/-- Uniform strict monotonicity on compact sets: for a continuous, strictly monotone `b`, the
defect `(b ξ - b ξ')·(ξ - ξ')` has a positive lower bound on
`{|ξ| ≤ λ, |ξ'| ≤ λ, |ξ - ξ'| ≥ η}` (compactness). -/
theorem DE1_defect_pos {n : ℕ} {b : (Fin n → ℝ) → (Fin n → ℝ)} (hb : Continuous b)
    (hmono : ∀ ξ ξ' : Fin n → ℝ, ξ ≠ ξ' → 0 < dot (b ξ - b ξ') (ξ - ξ')) (lam η : ℝ)
    (hη : 0 < η) :
    ∃ m : ℝ, 0 < m ∧ ∀ ξ ξ' : Fin n → ℝ, len ξ ≤ lam → len ξ' ≤ lam → η ≤ len (ξ - ξ') →
      m ≤ dot (b ξ - b ξ') (ξ - ξ') := by
  set K : Set (Fin n → ℝ) := {ξ | len ξ ≤ lam} with hK_def
  have hK : IsCompact K := by
    refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) lam).image
      (PiLp.continuous_ofLp 2 _)).of_isClosed_subset
      (isClosed_le DE1_continuous_len continuous_const) fun ξ hξ => ?_
    refine ⟨WithLp.toLp 2 ξ, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_ofLp_eq_len]
    exact hξ
  set S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {q | len q.1 ≤ lam ∧ len q.2 ≤ lam ∧ η ≤ len (q.1 - q.2)} with hS_def
  have hSc : IsClosed S :=
    (isClosed_le (DE1_continuous_len.comp continuous_fst) continuous_const).inter
      ((isClosed_le (DE1_continuous_len.comp continuous_snd) continuous_const).inter
      (isClosed_le continuous_const (DE1_continuous_len.comp (continuous_fst.sub continuous_snd))))
  have hSk : IsCompact S :=
    (hK.prod hK).of_isClosed_subset hSc fun q hq => ⟨hq.1, hq.2.1⟩
  have hcc : Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) => dot (b q.1 - b q.2) (q.1 - q.2) :=
    continuous_dot.comp (((hb.comp continuous_fst).sub (hb.comp continuous_snd)).prodMk
      (continuous_fst.sub continuous_snd))
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun ξ ξ' h1 h2 h3 => ?_⟩
    have hmem : (ξ, ξ') ∈ S := ⟨h1, h2, h3⟩
    rw [hS] at hmem
    exact absurd hmem (Set.notMem_empty _)
  · obtain ⟨q0, hq0, hmin⟩ := hSk.exists_isMinOn hS hcc.continuousOn
    refine ⟨dot (b q0.1 - b q0.2) (q0.1 - q0.2), hmono _ _ fun heq => ?_,
      fun ξ ξ' h1 h2 h3 => hmin (show (ξ, ξ') ∈ S from ⟨h1, h2, h3⟩)⟩
    have h := hq0.2.2
    rw [heq, sub_self] at h
    have h0 : len (0 : Fin n → ℝ) = 0 := by simp [len, dot]
    linarith

/-- The exceptional sets of uniform monotonicity: measurable sets `N_m`, with `|N_m| → 0`, such
that for a.e. `x` every pair `|ξ|, |ξ'| ≤ λ`, `|ξ - ξ'| ≥ η` with defect
`(a(x, ξ) - a(x, ξ'))·(ξ - ξ') < 1/(m+1)` forces `x ∈ N_m` (a countable dense set of pairs and
`DE1_defect_pos`). -/
theorem DE1_exists_defect_null {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    (hmono : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ ξ ξ' : Fin n → ℝ, ξ ≠ ξ' → 0 < dot (a x ξ - a x ξ') (ξ - ξ'))
    (lam η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ → Set (Fin n → ℝ), (∀ m, MeasurableSet (N m)) ∧
      Tendsto (fun m => volume.restrict (Ω : Set (Fin n → ℝ)) (N m)) atTop (𝓝 0) ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ (m : ℕ) (ξ ξ' : Fin n → ℝ),
        len ξ ≤ lam → len ξ' ≤ lam → η ≤ len (ξ - ξ') →
        dot (a x ξ - a x ξ') (ξ - ξ') < 1 / ((m : ℝ) + 1) → x ∈ N m := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq ((Fin n → ℝ) × (Fin n → ℝ))
  set S' : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {q | len q.1 < lam + 1 ∧ len q.2 < lam + 1 ∧ η / 2 < len (q.1 - q.2)} with hS'_def
  have hS'o : IsOpen S' :=
    (isOpen_lt (DE1_continuous_len.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (DE1_continuous_len.comp continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const (DE1_continuous_len.comp (continuous_fst.sub continuous_snd))))
  -- measurable versions of the defects at the dense pairs
  have hcm : ∀ i, AEMeasurable (fun x => dot (a x (D i).1 - a x (D i).2) ((D i).1 - (D i).2))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun i =>
    continuous_dot.measurable.comp_aemeasurable
      (((ha.1 (D i).1).sub (ha.1 (D i).2)).prodMk aemeasurable_const)
  set c : ℕ → (Fin n → ℝ) → ℝ := fun i => (hcm i).mk _ with hc_def
  have hcmeas : ∀ i, Measurable (c i) := fun i => (hcm i).measurable_mk
  have hcae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ i,
      dot (a x (D i).1 - a x (D i).2) ((D i).1 - (D i).2) = c i x :=
    ae_all_iff.2 fun i => (hcm i).ae_eq_mk
  refine ⟨fun m => ⋃ i, {x | D i ∈ S' ∧ c i x < 1 / ((m : ℝ) + 1)},
    fun m => MeasurableSet.iUnion fun i =>
      (MeasurableSet.const _).inter (measurableSet_lt (hcmeas i) measurable_const), ?_, ?_⟩
  · -- the exceptional sets shrink to a null set
    have hanti : Antitone fun m : ℕ => ⋃ i, {x | D i ∈ S' ∧ c i x < 1 / ((m : ℝ) + 1)} := by
      intro m m' hmm' x hx
      obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion.1 hx
      refine Set.mem_iUnion.2 ⟨i, hi1, lt_of_lt_of_le hi2 ?_⟩
      have h : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hlim : Tendsto (fun m : ℕ => volume.restrict (Ω : Set (Fin n → ℝ))
          (⋃ i, {x | D i ∈ S' ∧ c i x < 1 / ((m : ℝ) + 1)})) atTop
        (𝓝 (volume.restrict (Ω : Set (Fin n → ℝ))
          (⋂ m : ℕ, ⋃ i, {x | D i ∈ S' ∧ c i x < 1 / ((m : ℝ) + 1)}))) :=
      tendsto_measure_iInter_atTop (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
        (fun m => (MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
          (measurableSet_lt (hcmeas i) measurable_const)).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
    have h0 : volume.restrict (Ω : Set (Fin n → ℝ))
        (⋂ m : ℕ, ⋃ i, {x | D i ∈ S' ∧ c i x < 1 / ((m : ℝ) + 1)}) = 0 := by
      refine measure_mono_null ?_ (measure_eq_zero_iff_ae_notMem.2
        (show ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), x ∉
          {x | ¬ (Continuous (a x) ∧ (∀ ξ ξ' : Fin n → ℝ, ξ ≠ ξ' →
            0 < dot (a x ξ - a x ξ') (ξ - ξ')) ∧ ∀ i,
              dot (a x (D i).1 - a x (D i).2) ((D i).1 - (D i).2) = c i x)} by
          filter_upwards [ha.2, hmono, hcae] with x h1 h2 h3
          exact fun h => h ⟨h1, h2, h3⟩))
      intro x hx hgood
      obtain ⟨hxc, hxm, hxe⟩ := hgood
      obtain ⟨mx, hmx, hmxle⟩ := DE1_defect_pos hxc hxm (lam + 1) (η / 2) (by linarith)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hmx
      obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 hx m)
      have h := hmxle (D i).1 (D i).2 hi1.1.le hi1.2.1.le hi1.2.2.le
      rw [hxe i] at h
      linarith
    rw [h0] at hlim
    exact hlim
  · filter_upwards [ha.2, hcae] with x hxc hxe
    intro m ξ ξ' h1 h2 h3 h4
    have hcx : Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        dot (a x q.1 - a x q.2) (q.1 - q.2) :=
      continuous_dot.comp (((hxc.comp continuous_fst).sub (hxc.comp continuous_snd)).prodMk
        (continuous_fst.sub continuous_snd))
    have hV : IsOpen (S' ∩ {q | dot (a x q.1 - a x q.2) (q.1 - q.2) < 1 / ((m : ℝ) + 1)}) :=
      hS'o.inter (isOpen_lt hcx continuous_const)
    have hq : (ξ, ξ') ∈ S' ∩ {q | dot (a x q.1 - a x q.2) (q.1 - q.2) < 1 / ((m : ℝ) + 1)} :=
      ⟨⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩, h4⟩
    obtain ⟨i, hi⟩ := hD.exists_mem_open hV ⟨_, hq⟩
    refine Set.mem_iUnion.2 ⟨i, hi.1, ?_⟩
    rw [← hxe i]
    exact hi.2

/-- A sequence that is Cauchy in measure has an a.e. convergent subsequence (Borel–Cantelli on
the sets where consecutive terms differ by more than `2⁻ⁱ`). -/
theorem DE1_exists_subseq_ae_of_cauchy {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → α → E}
    (hf : ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ j l, N ≤ j → N ≤ l →
      μ {x | η < ‖f j x - f l x‖} ≤ ENNReal.ofReal δ) :
    ∃ (σ : ℕ → ℕ) (G : α → E), StrictMono σ ∧
      ∀ᵐ x ∂μ, Tendsto (fun j => f (σ j) x) atTop (𝓝 (G x)) := by
  choose N hN using fun i : ℕ =>
    hf ((1 / 2 : ℝ) ^ i) (by positivity) ((1 / 2 : ℝ) ^ i) (by positivity)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℕ, ∀ i, σ i = i + ∑ k ∈ Finset.range (i + 1), N k :=
    ⟨_, fun _ => rfl⟩
  have hσN : ∀ i, N i ≤ σ i := fun i => by
    rw [hσ]
    exact le_add_left (Finset.single_le_sum (f := N) (fun k _ => Nat.zero_le _)
      (Finset.self_mem_range_succ i))
  have hσs : StrictMono σ := strictMono_nat_of_lt_succ fun i => by
    rw [hσ, hσ, Finset.sum_range_succ _ (i + 1)]
    omega
  have hA : ∀ i, μ {x | (1 / 2 : ℝ) ^ i < ‖f (σ (i + 1)) x - f (σ i) x‖} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ i) := fun i =>
    hN i (σ (i + 1)) (σ i) ((hσN i).trans (hσs.monotone (Nat.le_succ i))) (hσN i)
  have hsum : ∑' i, μ {x | (1 / 2 : ℝ) ^ i < ‖f (σ (i + 1)) x - f (σ i) x‖} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hA)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  refine ⟨σ, fun x => limUnder atTop (fun i => f (σ i) x), hσs, ?_⟩
  filter_upwards [ae_eventually_notMem hsum] with x hx
  obtain ⟨I, hI⟩ := eventually_atTop.1 hx
  have hcs : CauchySeq (fun i => f (σ (i + I)) x) := by
    refine cauchySeq_of_le_geometric_two (C := 2) fun i => ?_
    have h : ‖f (σ (i + I + 1)) x - f (σ (i + I)) x‖ ≤ (1 / 2 : ℝ) ^ (i + I) :=
      not_lt.1 (hI (i + I) (by omega))
    rw [dist_eq_norm, norm_sub_rev, show i + 1 + I = i + I + 1 by omega]
    calc ‖f (σ (i + I + 1)) x - f (σ (i + I)) x‖ ≤ (1 / 2 : ℝ) ^ (i + I) := h
      _ ≤ (1 / 2 : ℝ) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 2 / 2 / 2 ^ i := by rw [div_self two_ne_zero, one_div_pow]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  exact tendsto_nhds_limUnder ⟨L, (tendsto_add_atTop_iff_nat I).1 hL⟩

/-- `|T_k t| = k` when `|t| ≥ k`. -/
theorem DE1_abs_trunc_eq {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : k ≤ |t|) : |trunc k hk t| = k := by
  unfold trunc
  rcases le_abs.1 ht with h | h
  · rw [min_eq_right h, max_eq_right (by linarith), abs_of_pos hk]
  · rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_neg, abs_of_pos hk]

section SubseqGradAe

variable {n : ℕ} (hn : 1 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    (hmono : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ ξ ξ' : Fin n → ℝ, ξ ≠ ξ' → 0 < dot (a x ξ - a x ξ') (ξ - ξ'))
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {F : ℕ → (Fin n → ℝ) → ℝ} {w : ℕ → SobolevSpace Ω p}
    (hF : ∀ j, Integrable (F j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {B : ℝ} (hFB : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |F j x| ≤ B)
    (hw : ∀ j, w j ∈ zeroTraceSubspace Ω p)
    (heq : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), F j x * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    {C : ℝ} (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p,
      v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ}

include hn hΩ hp ha hmono hF hFB hw heq hC

/-- Step 4, a.e. convergence of the gradients: energy solutions `w_j ∈ W^{1,p}_0(Ω)` of
`-div a(x, Dw_j) = F_j - div g` with `‖F_j‖₁ ≤ B`, truncation estimates
`‖D T_k w_j‖ₚ^p ≤ C k` and `w_j → u` a.e. have gradients that are Cauchy in measure, hence a
subsequence of gradients converging a.e. Off `{|Dw_j| > λ} ∪ {|Dw_l| > λ}` (small by the level
estimates and Poincaré), off `{|w_j - w_l| ≥ ε}` (small by convergence in measure) and off the
exceptional set of `DE1_exists_defect_null`, a gap `|Dw_j - Dw_l| > η` forces a monotonicity defect
`≥ 1/(m+1)`, whose set is small since `∫_{|w_j - w_l| < ε}` of the defect is at most
`2 ε B` (`DE1_trunc_defect_le`). -/
theorem DE1_exists_subseq_grad_ae
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), Tendsto (fun j => (w j).value x) atTop (𝓝
      (u x))) :
    ∃ (σ : ℕ → ℕ) (G : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)), StrictMono σ ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => (w (σ j)).grad x) atTop (𝓝 (G x)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨K, hK0, hK⟩ := DE1_norm_le_grad hn Ω hΩ p
  have hp0 : 0 < p := by linarith
  have hC0 : 0 ≤ C := by
    obtain ⟨v, -, -, -, hv⟩ := hC 0 1 one_pos
    have h := (Real.rpow_nonneg (norm_nonneg v.grad) p).trans hv
    linarith
  -- level-set estimate `|{|w_j| ≥ k}| ≤ K^p C k / k^p`
  have hlev : ∀ j (k : ℝ), 0 < k → volume.restrict (Ω : Set (Fin n → ℝ))
      {x | k ≤ |(w j).value x|} ≤ ENNReal.ofReal (K ^ p * C * k * (k ^ p)⁻¹) := by
    intro j k hk
    obtain ⟨v, hv0, hvv, -, hvg⟩ := hC j k hk
    have hkp : 0 < k ^ p := Real.rpow_pos_of_pos hk p
    have h1 := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (v.value x)) p)
      (integrable_norm_rpow v.value) (k ^ p)
    rw [integral_Lp_norm_rpow] at h1
    have h2 : ‖v.value‖ ^ p ≤ K ^ p * (C * k) := by
      have h3 : ‖v.value‖ ≤ K * ‖v.grad‖ := (sobolev_norm_value_le v).trans (hK ⟨v, hv0⟩)
      calc ‖v.value‖ ^ p ≤ (K * ‖v.grad‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) h3 hp0.le
        _ = K ^ p * ‖v.grad‖ ^ p := Real.mul_rpow hK0.le (norm_nonneg _)
        _ ≤ K ^ p * (C * k) := mul_le_mul_of_nonneg_left hvg (Real.rpow_nonneg hK0.le _)
    calc volume.restrict (Ω : Set (Fin n → ℝ)) {x | k ≤ |(w j).value x|}
        ≤ volume.restrict (Ω : Set (Fin n → ℝ)) {x | k ^ p ≤ ‖v.value x‖ ^ p} := by
          refine measure_mono_ae ?_
          filter_upwards [hvv] with x hx hxk
          rw [hx, Real.norm_eq_abs, DE1_abs_trunc_eq hk hxk]
      _ = ENNReal.ofReal ((volume.restrict (Ω : Set (Fin n → ℝ))).real
          {x | k ^ p ≤ ‖v.value x‖ ^ p}) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (K ^ p * C * k * (k ^ p)⁻¹) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← div_eq_mul_inv, le_div_iff₀ hkp, mul_comm]
          linarith
  -- gradient tails `|{|Dw_j| > λ}| ≤ K^p C k / k^p + C k / λ^p`
  have hgt : ∀ j (k lam : ℝ), 0 < k → 0 < lam → volume.restrict (Ω : Set (Fin n → ℝ))
      {x | lam < ‖(w j).grad x‖} ≤
        ENNReal.ofReal (K ^ p * C * k * (k ^ p)⁻¹) + ENNReal.ofReal (C * k * (lam ^ p)⁻¹) := by
    intro j k lam hk hlam
    obtain ⟨v, -, -, hvgr, hvg⟩ := hC j k hk
    have hlp : 0 < lam ^ p := Real.rpow_pos_of_pos hlam p
    have hcheb : volume.restrict (Ω : Set (Fin n → ℝ)) {x | lam ^ p ≤ ‖v.grad x‖ ^ p} ≤
        ENNReal.ofReal (C * k * (lam ^ p)⁻¹) := by
      have h1 := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (v.grad x)) p)
        (integrable_norm_rpow v.grad) (lam ^ p)
      rw [integral_Lp_norm_rpow] at h1
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv, le_div_iff₀ hlp, mul_comm]
      exact h1.trans hvg
    calc volume.restrict (Ω : Set (Fin n → ℝ)) {x | lam < ‖(w j).grad x‖}
        ≤ volume.restrict (Ω : Set (Fin n → ℝ))
            ({x | k ≤ |(w j).value x|} ∪ {x | lam ^ p ≤ ‖v.grad x‖ ^ p}) := by
          refine measure_mono_ae ?_
          filter_upwards [hvgr] with x hx hxl
          by_cases h : |(w j).value x| < k
          · right
            change lam ^ p ≤ ‖v.grad x‖ ^ p
            rw [hx]
            simp only [h, ↓reduceIte]
            exact Real.rpow_le_rpow hlam.le (le_of_lt hxl) hp0.le
          · exact Or.inl (not_lt.1 h)
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add (hlev j k hk) hcheb)
  have hconv := tendstoInMeasure_of_tendsto_ae (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    (fun j => Lp.aestronglyMeasurable (w j).value) hu
  refine DE1_exists_subseq_ae_of_cauchy (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    (f := fun j x => (w j).grad x) fun η hη δ hδ => ?_
  have hδ8 : 0 < δ / 8 := by positivity
  -- the level `k`
  obtain ⟨k, hk1, hkb⟩ : ∃ k : ℝ, 1 ≤ k ∧ K ^ p * C * k * (k ^ p)⁻¹ ≤ δ / 8 := by
    have ht : Tendsto (fun k : ℝ => K ^ p * C * k ^ (-(p - 1))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).const_mul (K ^ p * C)
      rwa [mul_zero] at h
    obtain ⟨k0, hk0⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hδ8))
    refine ⟨max k0 1, le_max_right _ _, ?_⟩
    have hkpos : 0 < max k0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have e : K ^ p * C * max k0 1 * (max k0 1 ^ p)⁻¹ = K ^ p * C * max k0 1 ^ (-(p - 1)) := by
      rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add hkpos, Real.rpow_one,
        Real.rpow_neg hkpos.le]
      ring
    rw [e]
    exact hk0 _ (le_max_left _ _)
  have hk0 : 0 < k := by linarith
  -- the gradient level `λ`
  obtain ⟨lam, hlam0, hlamb⟩ : ∃ lam : ℝ, 0 < lam ∧ C * k * (lam ^ p)⁻¹ ≤ δ / 8 := by
    have ht : Tendsto (fun lam : ℝ => C * k * lam ^ (-p)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hp0).const_mul (C * k)
      rwa [mul_zero] at h
    obtain ⟨l0, hl0⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hδ8))
    have hlpos : 0 < max l0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨max l0 1, hlpos, ?_⟩
    rw [← Real.rpow_neg hlpos.le]
    exact hl0 _ (le_max_left _ _)
  -- the exceptional set of uniform monotonicity
  obtain ⟨N, -, hNlim, hNae⟩ := DE1_exists_defect_null hΩ ha hmono lam η hη
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hNlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ8)))
  have hNm := hm m le_rfl
  -- the closeness `ε` of the values
  set ε : ℝ := δ / (16 * ((m : ℝ) + 1) * (|B| + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hδ16 : 0 < δ / 16 := by positivity
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((hconv (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.2 (by positivity))).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ16)))
  have hN0' : ∀ j, N0 ≤ j → volume.restrict (Ω : Set (Fin n → ℝ))
      {x | ε / 2 ≤ dist ((w j).value x) (u x)} ≤ ENNReal.ofReal (δ / 16) := fun j hj =>
    (measure_mono fun x hx => show ENNReal.ofReal (ε / 2) ≤ edist ((w j).value x) (u x) by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hx).trans (hN0 j hj)
  refine ⟨N0, fun j l hj hl => ?_⟩
  obtain ⟨hint, hdef⟩ := DE1_trunc_defect_le (hF j) (hF l) (hw j) (hw l) (heq j) (heq l) hε
  set ind : (Fin n → ℝ) → ℝ := fun x => {x | |(w j).value x - (w l).value x| < ε}.indicator
    (fun x => dot (a x (WithLp.ofLp ((w j).grad x)) - a x (WithLp.ofLp ((w l).grad x)))
      (WithLp.ofLp ((w j).grad x) - WithLp.ofLp ((w l).grad x))) x with hind
  have hind0 : 0 ≤ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ind := by
    filter_upwards [hmono] with x hx
    simp only [hind, Pi.zero_apply]
    by_cases hxs : x ∈ {x | |(w j).value x - (w l).value x| < ε}
    · rw [Set.indicator_of_mem hxs]
      by_cases he : WithLp.ofLp ((w j).grad x) = WithLp.ofLp ((w l).grad x)
      · rw [he, sub_self, sub_self]
        simp [dot]
      · exact (hx _ _ he).le
    · rw [Set.indicator_of_notMem hxs]
  -- the defect set is small
  have hS : (volume.restrict (Ω : Set (Fin n → ℝ))).real {x | 1 / ((m : ℝ) + 1) ≤ ind x} ≤
      δ / 8 := by
    have h1 := mul_meas_ge_le_integral_of_nonneg hind0 hint (1 / ((m : ℝ) + 1))
    have hX : ∫ x in (Ω : Set (Fin n → ℝ)), ind x ≤ ε * (2 * (|B| + 1)) :=
      hdef.trans (mul_le_mul_of_nonneg_left (by linarith [hFB j, hFB l, le_abs_self B]) hε.le)
    have h2 := h1.trans hX
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h2
    have e : ε * (2 * (|B| + 1)) * ((m : ℝ) + 1) = δ / 8 := by
      rw [hε_def]
      field_simp
      ring
    linarith
  -- the values are close in measure
  have hjl : ∀ x, ε ≤ |(w j).value x - (w l).value x| →
      ε / 2 ≤ dist ((w j).value x) (u x) ∨ ε / 2 ≤ dist ((w l).value x) (u x) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have h := dist_triangle_right ((w j).value x) ((w l).value x) (u x)
    rw [Real.dist_eq] at h
    linarith [hcon.1, hcon.2]
  -- the inclusion
  have hsub : {x | η < ‖(w j).grad x - (w l).grad x‖} ≤ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      ((((({x | lam < ‖(w j).grad x‖} ∪ {x | lam < ‖(w l).grad x‖}) ∪
        {x | ε / 2 ≤ dist ((w j).value x) (u x)}) ∪ {x | ε / 2 ≤ dist ((w l).value x) (u x)}) ∪
          N m) ∪ {x | 1 / ((m : ℝ) + 1) ≤ ind x}) := by
    filter_upwards [hNae] with x hxN hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hcon
    have hlt : |(w j).value x - (w l).value x| < ε := by
      by_contra hge
      rcases hjl x (not_lt.1 hge) with h | h <;> linarith
    have hindx : ind x = dot (a x (WithLp.ofLp ((w j).grad x)) - a x (WithLp.ofLp ((w l).grad x)))
        (WithLp.ofLp ((w j).grad x) - WithLp.ofLp ((w l).grad x)) := by
      simp only [hind]
      exact Set.indicator_of_mem (show x ∈ {x | |(w j).value x - (w l).value x| < ε} from hlt) _
    refine h5 (hxN m (WithLp.ofLp ((w j).grad x)) (WithLp.ofLp ((w l).grad x)) ?_ ?_ ?_ ?_)
    · rw [← norm_ofLp_eq_len]; exact h1
    · rw [← norm_ofLp_eq_len]; exact h2
    · rw [← WithLp.ofLp_sub, ← norm_ofLp_eq_len]; exact hx.le
    · rw [← hindx]; exact h6
  -- adding up
  have r1 : (volume.restrict (Ω : Set (Fin n → ℝ))).real {x | lam < ‖(w j).grad x‖} ≤ δ / 4 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hgt j k lam hk0 hlam0).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have r2 : (volume.restrict (Ω : Set (Fin n → ℝ))).real {x | lam < ‖(w l).grad x‖} ≤ δ / 4 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hgt l k lam hk0 hlam0).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have r3 : (volume.restrict (Ω : Set (Fin n → ℝ))).real
      {x | ε / 2 ≤ dist ((w j).value x) (u x)} ≤ δ / 16 :=
    ENNReal.toReal_le_of_le_ofReal hδ16.le (hN0' j hj)
  have r4 : (volume.restrict (Ω : Set (Fin n → ℝ))).real
      {x | ε / 2 ≤ dist ((w l).value x) (u x)} ≤ δ / 16 :=
    ENNReal.toReal_le_of_le_ofReal hδ16.le (hN0' l hl)
  have r5 : (volume.restrict (Ω : Set (Fin n → ℝ))).real (N m) ≤ δ / 8 :=
    ENNReal.toReal_le_of_le_ofReal hδ8.le hNm
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  have u1 := measureReal_union_le (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    ((((({x | lam < ‖(w j).grad x‖} ∪ {x | lam < ‖(w l).grad x‖}) ∪
      {x | ε / 2 ≤ dist ((w j).value x) (u x)}) ∪ {x | ε / 2 ≤ dist ((w l).value x) (u x)}) ∪
        N m)) {x | 1 / ((m : ℝ) + 1) ≤ ind x}
  have u2 := measureReal_union_le (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    ((({x | lam < ‖(w j).grad x‖} ∪ {x | lam < ‖(w l).grad x‖}) ∪
      {x | ε / 2 ≤ dist ((w j).value x) (u x)}) ∪ {x | ε / 2 ≤ dist ((w l).value x) (u x)}) (N m)
  have u3 := measureReal_union_le (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    (({x | lam < ‖(w j).grad x‖} ∪ {x | lam < ‖(w l).grad x‖}) ∪
      {x | ε / 2 ≤ dist ((w j).value x) (u x)}) {x | ε / 2 ≤ dist ((w l).value x) (u x)}
  have u4 := measureReal_union_le (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    ({x | lam < ‖(w j).grad x‖} ∪ {x | lam < ‖(w l).grad x‖})
      {x | ε / 2 ≤ dist ((w j).value x) (u x)}
  have u5 := measureReal_union_le (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    {x | lam < ‖(w j).grad x‖} {x | lam < ‖(w l).grad x‖}
  change (volume.restrict (Ω : Set (Fin n → ℝ))).real _ ≤ δ
  linarith

end SubseqGradAe

end PLaplace.DMOP

end
