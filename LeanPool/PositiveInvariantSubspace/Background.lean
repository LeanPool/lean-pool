/-
Copyright (c) 2026 Pedro Tradacete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro Tradacete
-/
module

public import LeanPool.PositiveInvariantSubspace.Cyclicity
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-! The atomic comparison, invariant ideals and compression obstruction in the introduction. -/

@[expose] public section

noncomputable section
open MeasureTheory Polynomial Filter
open scoped ComplexOrder Topology ENNReal

namespace PositiveInvariantSubspace

namespace Atomic

/-- The scalar ℓᵖ sequence space with coordinates indexed by natural numbers. -/
abbrev Seq (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) := lp (fun _ : ℕ => 𝕜) p
variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- §1. Positivity on the real or complex coordinate lattice. -/
def PositiveSeq (T : Op 𝕜 (Seq 𝕜 p)) : Prop :=
  ∀ x : Seq 𝕜 p, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ (T x) i

/-- §1. Matrix entries in the canonical basis, with row index first. -/
def coefficient (T : Op 𝕜 (Seq 𝕜 p)) (i j : ℕ) : 𝕜 :=
  T (lp.single p j (1 : 𝕜)) i

/-- §1. The directed graph of strictly positive matrix entries. -/
def arrow (T : Op 𝕜 (Seq 𝕜 p)) (j i : ℕ) : Prop := 0 < coefficient T i j

theorem coefficient_nonneg {T : Op 𝕜 (Seq 𝕜 p)} (hT : PositiveSeq T) (i j : ℕ) :
    0 ≤ coefficient T i j := by
  apply hT
  intro r
  by_cases h : r = j <;> simp [*]

theorem mono_power {T : Op 𝕜 (Seq 𝕜 p)} (hT : PositiveSeq T) (k : ℕ)
    {x y : Seq 𝕜 p} (h : ∀ i, x i ≤ y i) : ∀ i, (T ^ k) x i ≤ (T ^ k) y i := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro i
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    have hn (r : ℕ) : 0 ≤ (((T ^ k) y - (T ^ k) x : Seq 𝕜 p) r) := sub_nonneg.mpr (ih r)
    have hh := hT _ hn i
    rw [map_sub] at hh
    exact sub_nonneg.mp hh

private theorem power_positive {T : Op 𝕜 (Seq 𝕜 p)} (hT : PositiveSeq T) (n : ℕ) :
    PositiveSeq (T ^ n) := by
  intro x hx i
  have hh := mono_power hT n (x := 0) (y := x) (by simpa using hx) i
  simpa using hh

private theorem entry_estimate {T : Op 𝕜 (Seq 𝕜 p)} (hT : PositiveSeq T)
    {x : Seq 𝕜 p} (hx : ∀ i, 0 ≤ x i) (a b : ℕ) :
    RCLike.re (x a) * RCLike.re (coefficient T b a) ≤ RCLike.re (T x b) := by
  let e : Seq 𝕜 p := lp.single p a (1 : 𝕜)
  have he (r : ℕ) : ((x a) • e : Seq 𝕜 p) r ≤ x r := by
    change x a * (lp.single p a (1 : 𝕜) : Seq 𝕜 p) r ≤ x r
    by_cases h : r = a
    · simp [h]
    · simpa [Pi.single_eq_of_ne h] using hx r
  have hh : T ((x a) • e) b ≤ T x b := by simpa using mono_power hT 1 he b
  rw [map_smul] at hh
  have h := (RCLike.le_iff_re_im.mp hh).1
  change RCLike.re (x a * coefficient T b a) ≤ _ at h
  simpa [RCLike.mul_re, (RCLike.nonneg_iff.mp (hx a)).2] using h

private theorem path_entries {T : Op 𝕜 (Seq 𝕜 p)} (hT : PositiveSeq T) (v : ℕ → ℕ)
    (k : ℕ) {x : Seq 𝕜 p} (hx : ∀ i, 0 ≤ x i) :
    RCLike.re (x (v 0)) * (∏ j ∈ Finset.range k, RCLike.re (coefficient T (v (j + 1)) (v j)))
    ≤ RCLike.re ((T ^ k) x (v k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, pow_succ', mul_apply_eq_comp]
    exact (mul_le_mul_of_nonneg_right ih
      (RCLike.nonneg_iff.mp (coefficient_nonneg hT _ _)).1).trans
      (entry_estimate hT (power_positive hT k x hx) _ _)

theorem cycle_entries {T : Op 𝕜 (Seq 𝕜 p)} (hT : PositiveSeq T) {k : ℕ}
    (v : ℕ → ℕ) (hcycle : v k = v 0) (hedges : ∀ j < k, arrow T (v j) (v (j + 1))) :
    let c := ∏ j ∈ Finset.range k, RCLike.re (coefficient T (v (j + 1)) (v j))
    0 < c ∧ ∀ n : ℕ, c ^ n ≤ RCLike.re (coefficient (T ^ (k * n)) (v 0) (v 0)) := by
  dsimp only
  set c := ∏ j ∈ Finset.range k, RCLike.re (coefficient T (v (j + 1)) (v j))
  have hc : 0 < c := Finset.prod_pos fun j hj => (RCLike.pos_iff.mp (hedges j (Finset.mem_range.mp
    hj))).1
  refine ⟨hc, fun n => ?_⟩
  induction n with
  | zero => simp [coefficient]
  | succ n ih =>
    let e : Seq 𝕜 p := lp.single p (v 0) (1 : 𝕜)
    have he (r : ℕ) : 0 ≤ e r := by by_cases h : r = v 0 <;> simp [e, *]
    have hh := path_entries hT v k (power_positive hT (k * n) e he)
    rw [hcycle] at hh
    rw [pow_succ, Nat.mul_succ, add_comm, pow_add]
    exact (mul_le_mul_of_nonneg_right ih hc.le).trans hh

private theorem positive_closed : IsClosed {T : Op 𝕜 (Seq 𝕜 p) | PositiveSeq T} := by
  simp only [PositiveSeq, Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun i => ?_
  have h : Continuous (fun T : Op 𝕜 (Seq 𝕜 p) => T x i) :=
    (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p i).continuous.comp
      (continuous_id.clm_apply continuous_const)
  exact isClosed_le continuous_const h

private theorem positive_mul {A B : Op 𝕜 (Seq 𝕜 p)} (hA : PositiveSeq A)
    (hB : PositiveSeq B) : PositiveSeq (A * B) := fun x hx => hA _ (hB x hx)

private theorem positive_smul {T : Op 𝕜 (Seq 𝕜 p)} (hT : PositiveSeq T) {t : ℝ} (ht : 0 ≤ t) :
    PositiveSeq ((t : 𝕜) • T) := by
  intro x hx i
  change 0 ≤ (t : 𝕜) * T x i
  exact mul_nonneg (RCLike.nonneg_iff.mpr (by simp [ht])) (hT x hx i)

private theorem positive_neumann {X : Op 𝕜 (Seq 𝕜 p)} (hX : PositiveSeq X) (h : ‖X‖ < 1) :
    PositiveSeq (Ring.inverse (1 - X)) := by
  have hh : HasSum (fun n : ℕ => X ^ n) (Ring.inverse (1 - X)) := by
    rw [NormedRing.inverse_one_sub X h]
    exact (summable_geometric_of_norm_lt_one h).hasSum
  apply positive_closed.mem_of_tendsto hh
  filter_upwards with I
  intro x hx i
  simpa only [sum_apply, FunLike.coe_sum, Finset.sum_apply] using
    Finset.sum_nonneg (s := I) (fun n _ => power_positive hX n x hx i)

/-- Positivity of the inverse propagates along the regular real interval by a local Neumann
  series. -/
private theorem positive_inverse_interval {T : Op 𝕜 (Seq 𝕜 p)} (hT : PositiveSeq T)
    {b : ℝ} (hb : 0 ≤ b) (hu : ∀ t ∈ Set.Icc 0 b, IsUnit (1 - (t : 𝕜) • T)) :
    PositiveSeq (Ring.inverse (1 - (b : 𝕜) • T)) := by
  let A (t : ℝ) : Op 𝕜 (Seq 𝕜 p) := 1 - (t : 𝕜) • T
  let P := {t : ℝ | PositiveSeq (Ring.inverse (A t))}
  have hA : Continuous A := by unfold A; fun_prop
  have hc : ContinuousOn (fun t => Ring.inverse (A t)) (Set.Icc 0 b) := by
    intro t ht
    have H : ContinuousAt Ring.inverse (A t) := NormedRing.inverse_continuousAt (hu t ht).unit
    exact H.comp_continuousWithinAt hA.continuousWithinAt
  have hclosed : IsClosed (P ∩ Set.Icc 0 b) := by
    rw [Set.inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc positive_closed
  have h0 : (0 : ℝ) ∈ P := by
    change PositiveSeq (Ring.inverse (1 - ((0 : ℝ) : 𝕜) • T))
    simpa using (show PositiveSeq (1 : Op 𝕜 (Seq 𝕜 p)) from fun x hx => hx)
  apply (hclosed.Icc_subset_of_forall_mem_nhdsWithin h0 ?_) (Set.right_mem_Icc.mpr hb)
  rintro t ⟨ht, ht0, htb⟩
  let B := Ring.inverse (A t)
  let K := T * B
  have hunit := hu t ⟨ht0, htb.le⟩
  have hcancel : B * A t = 1 := Ring.inverse_mul_cancel _ hunit
  have hs : Continuous (fun s : ℝ => ((s - t : ℝ) : 𝕜) • K) :=
    by fun_prop
  have hsmall : ∀ᶠ s in 𝓝 t, ‖((s - t : ℝ) : 𝕜) • K‖ < 1 :=
    hs.norm.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds] with s hst hsmall
  let X := ((s - t : ℝ) : 𝕜) • K
  have hident : A s = (1 - X) * A t := by
    rw [sub_mul, one_mul]
    change 1 - (s : 𝕜) • T = A t - ((((s - t : ℝ) : 𝕜) • (T * B)) * A t)
    rw [smul_mul_assoc, mul_assoc, hcancel, mul_one]
    dsimp [A]
    rw [RCLike.ofReal_sub, sub_smul]
    abel
  change PositiveSeq (Ring.inverse (A s))
  rw [hident, Ring.inverse_mul (Or.inr hunit)]
  exact positive_mul ht (positive_neumann (positive_smul (positive_mul hT ht)
    (sub_nonneg.mpr (le_of_lt hst))) hsmall)

private theorem inverse_ray_unit {T : Op 𝕜 (Seq 𝕜 p)} {r : ℝ}
    (hs : spectralRadius 𝕜 T < ENNReal.ofReal r) (t : ℝ) (ht : t ∈ Set.Icc 0 r⁻¹) :
    IsUnit (1 - (t : 𝕜) • T) := by
  rcases ht.1.eq_or_lt with he | htpos
  · simp [← he]
  have hinv : r ≤ t⁻¹ := by
    simpa using (inv_anti₀ htpos ht.2)
  have heq : (‖((t⁻¹ : ℝ) : 𝕜)‖₊ : ℝ≥0∞) = ENNReal.ofReal t⁻¹ := by
    change ‖((t⁻¹ : ℝ) : 𝕜)‖ₑ = _
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr htpos)]
  have hunit := spectrum.mem_resolventSet_of_spectralRadius_lt (𝕜 := 𝕜) (a := T)
    (k := ((t⁻¹ : ℝ) : 𝕜)) (heq ▸ (hs.trans_le (ENNReal.ofReal_le_ofReal hinv)))
  have htunit : IsUnit (t : 𝕜) := isUnit_iff_ne_zero.mpr (RCLike.ofReal_ne_zero.mpr htpos.ne')
  have H := (htunit.map (algebraMap 𝕜 (Op 𝕜 (Seq 𝕜 p)))).mul
    (spectrum.mem_resolventSet_iff.mp hunit)
  rw [mul_sub, ← map_mul, ← RCLike.ofReal_mul, mul_inv_cancel₀ htpos.ne',
    RCLike.ofReal_one, map_one, ← Algebra.smul_def] at H
  exact H

/-- The positive inverse applied to a basis vector gives a positive supersolution along a cycle. -/
private theorem cycle_le_power {T : Op 𝕜 (Seq 𝕜 p)} (hT : PositiveSeq T) (k : ℕ)
    (v : ℕ → ℕ) (hcycle : v k = v 0) {r : ℝ} (hr : 0 < r)
    (hs : spectralRadius 𝕜 T < ENNReal.ofReal r) :
    (∏ j ∈ Finset.range k, RCLike.re (coefficient T (v (j + 1)) (v j))) ≤ r ^ k := by
  let e : Seq 𝕜 p := lp.single p (v 0) (1 : 𝕜)
  let A : Op 𝕜 (Seq 𝕜 p) := 1 - ((r⁻¹ : ℝ) : 𝕜) • T
  let y := (Ring.inverse A) e
  have he (i : ℕ) : 0 ≤ e i := by by_cases h : i = v 0 <;> simp [e, *]
  have hy : ∀ i, 0 ≤ y i :=
    positive_inverse_interval hT (inv_nonneg.mpr hr.le) (inverse_ray_unit hs) e he
  have hunit := inverse_ray_unit hs r⁻¹ (Set.right_mem_Icc.mpr (inv_nonneg.mpr hr.le))
  have hsol : A y = e := congrArg (fun M : Op 𝕜 (Seq 𝕜 p) => M e) (Ring.mul_inverse_cancel A hunit)
  have hcoord (i : ℕ) : RCLike.re (y i) - r⁻¹ * RCLike.re (T y i) = RCLike.re (e i) := by
    have H := congrArg (fun z : Seq 𝕜 p => RCLike.re (z i)) hsol
    change RCLike.re (y i - ((r⁻¹ : ℝ) : 𝕜) * T y i) = _ at H
    simpa only [map_sub, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
      sub_zero] using H
  have hpos : 0 < RCLike.re (y (v 0)) := by
    have h := hcoord (v 0)
    simp [e] at h
    linarith [mul_nonneg (inv_nonneg.mpr hr.le) (RCLike.nonneg_iff.mp (hT y hy (v 0))).1]
  have hty (i : ℕ) : RCLike.re (T y i) ≤ r * RCLike.re (y i) := by
    have h := hcoord i
    have hi := (RCLike.nonneg_iff.mp (he i)).1
    have hh : r⁻¹ * RCLike.re (T y i) ≤ RCLike.re (y i) := by linarith
    have H := mul_le_mul_of_nonneg_left hh hr.le
    simpa [← mul_assoc, hr.ne'] using H
  have hw (j : ℕ) : RCLike.re (y (v 0)) *
      (∏ l ∈ Finset.range j, RCLike.re (coefficient T (v (l + 1)) (v l))) ≤
      r ^ j * RCLike.re (y (v j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, pow_succ, mul_assoc]
      have hstep := mul_le_mul_of_nonneg_left
        ((entry_estimate hT hy (v j) (v (j + 1))).trans (hty _)) (pow_nonneg hr.le j)
      rw [← mul_assoc] at hstep
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right ih
        (RCLike.nonneg_iff.mp (coefficient_nonneg hT _ _)).1).trans hstep
  have hh := hw k
  rw [hcycle, mul_comm (r ^ k)] at hh
  exact (mul_le_mul_iff_right₀ hpos).mp hh

/-- §1. A positive cycle bounds both its repeated diagonal entries and the spectral radius. -/
theorem cycle_bound {T : Op 𝕜 (Seq 𝕜 p)} (hp : p < ∞) (hT : PositiveSeq T)
    {k : ℕ} (hk : 0 < k) (v : ℕ → ℕ) (hcycle : v k = v 0)
    (hedges : ∀ j < k, arrow T (v j) (v (j + 1))) :
    let c := ∏ j ∈ Finset.range k, RCLike.re (coefficient T (v (j + 1)) (v j))
    0 < c ∧ (∀ n : ℕ, c ^ n ≤ RCLike.re (coefficient (T ^ (k * n)) (v 0) (v 0))) ∧
      ENNReal.ofReal (c ^ (1 / (k : ℝ))) ≤ spectralRadius 𝕜 T := by
  lift p to NNReal using hp.ne
  obtain ⟨hc, hentries⟩ := cycle_entries hT v hcycle hedges
  refine ⟨hc, hentries, ?_⟩
  set c := ∏ j ∈ Finset.range k, RCLike.re (coefficient T (v (j + 1)) (v j))
  by_contra! h
  obtain ⟨u, hu, huc⟩ := exists_between h
  have hutop : u ≠ ∞ := (huc.trans_le le_top).ne
  have hu0 : 0 < u.toReal := ENNReal.toReal_pos (bot_le.trans_lt hu).ne' hutop
  have hur : spectralRadius 𝕜 T < ENNReal.ofReal u.toReal := by
    rwa [ENNReal.ofReal_toReal hutop]
  have hc' : c ≤ u.toReal ^ k := cycle_le_power hT k v hcycle hu0 hur
  have hcroot := Real.rpow_le_rpow hc.le hc' (inv_nonneg.mpr (Nat.cast_nonneg k))
  rw [Real.pow_rpow_inv_natCast hu0.le hk.ne'] at hcroot
  exact huc.not_ge (by simpa [one_div, ENNReal.ofReal_toReal hutop]
    using ENNReal.ofReal_le_ofReal hcroot)

/-- §1. The closed span of all coordinates reachable from i, including i itself. -/
def reachableSpan (T : Op 𝕜 (Seq 𝕜 p)) (i : ℕ) : Submodule 𝕜 (Seq 𝕜 p) :=
  (Submodule.span 𝕜 ((fun r => lp.single p r (1 : 𝕜)) ''
    {r | Relation.ReflTransGen (arrow T) i r})).topologicalClosure

private def supported (A : Set ℕ) : Submodule 𝕜 (Seq 𝕜 p) where
  carrier := {x | ∀ i ∉ A, x i = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg i hi; change f i + g i = 0; rw [hf i hi, hg i hi, add_zero]
  smul_mem' := by intro c f hf i hi; change c * f i = 0; rw [hf i hi, mul_zero]

private theorem supported_closed (A : Set ℕ) : IsClosed (supported (𝕜 := 𝕜) (p := p)
  A : Set (Seq 𝕜 p)) := by
  change IsClosed {x : Seq 𝕜 p | ∀ i, i ∉ A → x i = 0}
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p i).isClosed_ker

private theorem single_span (A : Set ℕ) (hp : p < ∞) :
    (Submodule.span 𝕜 ((fun r => lp.single p r (1 : 𝕜)) '' A)).topologicalClosure =
      supported (𝕜 := 𝕜) (p := p) A := by
  let V : Submodule 𝕜 (Seq 𝕜 p) := Submodule.span 𝕜 ((fun r => lp.single p r (1 : 𝕜)) '' A)
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ (supported_closed A)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩ j hj
    exact lp.single_apply_ne _ _ _ (fun h => hj (h ▸ hi))
  · intro f hf
    apply V.isClosed_topologicalClosure.mem_of_tendsto (lp.hasSum_single hp.ne f)
    filter_upwards with I
    apply V.topologicalClosure.sum_mem
    intro i _
    by_cases hi : i ∈ A
    · have h : lp.single p i (1 : 𝕜) ∈ V := Submodule.subset_span ⟨i, hi, rfl⟩
      have hh := V.le_topologicalClosure (V.smul_mem (f i) h)
      simpa only [← lp.single_smul, smul_eq_mul, mul_one] using hh
    · simp [hf i hi, lp.single_zero]

private theorem graph_walk {r : ℕ → ℕ → Prop} {i j : ℕ}
    (h : Relation.ReflTransGen r i j) :
    ∃ (k : ℕ) (v : ℕ → ℕ), v 0 = i ∧ v k = j ∧ ∀ l < k, r (v l) (v (l + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => i, rfl, rfl, by simp⟩
  | @tail a b _ hab ih =>
    obtain ⟨k, v, hv, hva, hh⟩ := ih
    refine ⟨k + 1, fun l => if l ≤ k then v l else b, by simpa using hv, by simp, ?_⟩
    intro l hl
    by_cases he : l = k
    · simpa [he, hva] using hab
    · simpa [show l ≤ k by omega, show l + 1 ≤ k by omega] using hh l (by omega)

private theorem arrow_no_return {T : Op 𝕜 (Seq 𝕜 p)} (hp : p < ∞) (hT : PositiveSeq T)
    (hr : spectralRadius 𝕜 T = 0) {i j : ℕ} (hji : arrow T j i) :
    ¬ Relation.ReflTransGen (arrow T) i j := by
  intro h
  obtain ⟨k, v, hv, hend, hwalk⟩ := graph_walk h
  let w (l : ℕ) := if l ≤ k then v l else i
  have hw : w (k + 1) = w 0 := by simp [w, hv]
  have hw' (l : ℕ) (hl : l < k + 1) : arrow T (w l) (w (l + 1)) := by
    by_cases he : l = k
    · simpa [w, he, hend] using hji
    · simpa [w, show l ≤ k by omega, show l + 1 ≤ k by omega] using hwalk l (by omega)
  obtain ⟨hc, -, hb⟩ := cycle_bound hp hT (Nat.succ_pos k) w hw hw'
  rw [hr] at hb
  exact (not_lt_of_ge hb) (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _))

private theorem reachable_invariant {T : Op 𝕜 (Seq 𝕜 p)} (hp : p < ∞) (hT : PositiveSeq T) (i : ℕ) :
    ClosedInvariant T (reachableSpan T i) := by
  let A := {r | Relation.ReflTransGen (arrow T) i r}
  let V := supported (𝕜 := 𝕜) (p := p) A
  have hspan : reachableSpan T i = V := single_span A hp
  have himp : reachableSpan T i ≤ V.comap T.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ ((supported_closed A).preimage T.continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩ r hr
    change coefficient T r j = 0
    exact ((coefficient_nonneg hT r j).eq_of_not_lt (fun he => hr (hj.tail he))).symm
  exact ⟨by rw [hspan]; exact supported_closed A, hspan.symm ▸ himp⟩

/-- §1. The reachable span is an invariant solid subspace separating the two endpoints. -/
theorem reachable_ideal {T : Op 𝕜 (Seq 𝕜 p)} (hp : p < ∞) (hT : PositiveSeq T)
    (hr : spectralRadius 𝕜 T = 0) {i j : ℕ} (hji : arrow T j i) :
    let M := reachableSpan T i
    ClosedInvariant T M ∧ lp.single p i (1 : 𝕜) ∈ M ∧ lp.single p j (1 : 𝕜) ∉ M ∧
    ∀ x ∈ M, ∀ y : Seq 𝕜 p, (∀ r, ‖y r‖ ≤ ‖x r‖) → y ∈ M := by
  let A := {r | Relation.ReflTransGen (arrow T) i r}
  let V := supported (𝕜 := 𝕜) (p := p) A
  have hspan : reachableSpan T i = V := single_span A hp
  dsimp only
  rw [hspan]
  refine ⟨hspan ▸ reachable_invariant hp hT i, ?_, ?_, ?_⟩
  · intro r hr
    exact lp.single_apply_ne _ _ _ (fun he => hr (he ▸ Relation.ReflTransGen.refl))
  · intro hj
    have hz := hj j (arrow_no_return hp hT hr hji)
    simp at hz
  · intro x hx y h r hr
    exact norm_le_zero_iff.mp (by simpa [hx r hr] using h r)

/-- §1. The quasinilpotent atomic case, including the zero operator. -/
theorem quasinilpotent_ideal {T : Op 𝕜 (Seq 𝕜 p)} (hp : p < ∞) (hT : PositiveSeq T)
    (hr : spectralRadius 𝕜 T = 0) :
    ∃ M : Submodule 𝕜 (Seq 𝕜 p), ClosedInvariant T M ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, ∀ y : Seq 𝕜 p, (∀ r, ‖y r‖ ≤ ‖x r‖) → y ∈ M := by
  by_cases hedge : ∃ j i, arrow T j i
  · obtain ⟨j, i, h⟩ := hedge
    obtain ⟨hi, hmem, hmiss, hsolid⟩ := reachable_ideal hp hT hr h
    refine ⟨_, hi, ?_, ?_, hsolid⟩
    · intro hz
      have hh : lp.single p i (1 : 𝕜) = (0 : Seq 𝕜 p) := by simpa [hz] using hmem
      simpa using congrArg (fun x : Seq 𝕜 p => x i) hh
    · intro ht
      exact hmiss (ht ▸ Submodule.mem_top)
  · have hs (j i : ℕ) : coefficient T i j = 0 :=
      ((coefficient_nonneg hT i j).eq_of_not_lt (fun h => hedge ⟨j, i, h⟩)).symm
    have hz (x : Seq 𝕜 p) : T x = 0 := by
      have hzero (i : ℕ) : T (lp.single p i (x i)) = 0 := by
        have h1 : T (lp.single p i (1 : 𝕜)) = 0 := by ext j; exact hs i j
        rw [← mul_one (x i), ← smul_eq_mul, lp.single_smul, map_smul, h1, smul_zero]
      exact ((lp.hasSum_single hp.ne x).mapL T).unique (by simp [hzero])
    let V := supported (𝕜 := 𝕜) (p := p) ({0} : Set ℕ)
    refine ⟨V, ⟨supported_closed _, ?_⟩, ?_, ?_, ?_⟩
    · intro x _
      change T x ∈ V
      rw [hz]; exact V.zero_mem
    · intro he
      have h0 : lp.single p 0 (1 : 𝕜) ∈ V := fun i hi => lp.single_apply_ne _ _ _ hi
      have hh : lp.single p 0 (1 : 𝕜) = (0 : Seq 𝕜 p) := by simpa [he] using h0
      simpa using congrArg (fun x : Seq 𝕜 p => x 0) hh
    · intro he
      have h1 : lp.single p 1 (1 : 𝕜) ∈ V := he ▸ Submodule.mem_top
      have h := h1 1 (by simp)
      simp at h
    · intro x hx y h r hr
      exact norm_le_zero_iff.mp (by simpa [hx r hr] using h r)

/-- §1. A local quasinilpotence criterion of Abramovich, Aliprantis and Burkinshaw. -/
theorem local_quasinilpotence {T : Op 𝕜 (Seq 𝕜 p)} (hp : p < ∞) (hT : PositiveSeq T)
    {u : Seq 𝕜 p} (hu : u ≠ 0) (hu_pos : ∀ i, 0 ≤ u i)
    (hlim : Tendsto (fun k : ℕ => ‖(T ^ k) u‖ ^ (1 / (k : ℝ))) atTop (𝓝 0)) :
    ∃ M : Submodule 𝕜 (Seq 𝕜 p), ClosedInvariant T M ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
  by_contra hn
  have full (i : ℕ) : reachableSpan T i = ⊤ := by
    by_contra htop
    apply hn
    refine ⟨_, reachable_invariant hp hT i, ?_, htop⟩
    intro hz
    have hei : lp.single p i (1 : 𝕜) ∈ reachableSpan T i :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, Relation.ReflTransGen.refl, rfl⟩)
    have hh : lp.single p i (1 : 𝕜) = (0 : Seq 𝕜 p) := by simpa [hz] using hei
    simpa using congrArg (fun x : Seq 𝕜 p => x i) hh
  have reach (i j : ℕ) : Relation.ReflTransGen (arrow T) i j := by
    by_contra hj
    have h : lp.single p j (1 : 𝕜) ∈ reachableSpan T i := (full i).symm ▸ Submodule.mem_top
    unfold reachableSpan at h
    rw [single_span _ hp] at h
    have hh := h j hj
    simp at hh
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (by ext j; exact h j)
  obtain ⟨l, v, h0, hl, hwalk⟩ := graph_walk (reach i (i + 1))
  have hlpos : 0 < l := by
    by_contra! hz
    have hl0 : l = 0 := by omega
    rw [hl0, h0] at hl
    omega
  have hedge : arrow T i (v 1) := by simpa [h0] using hwalk 0 hlpos
  obtain ⟨m, q, hq0, hqm, hq⟩ := graph_walk (reach (v 1) i)
  let w : ℕ → ℕ := fun n => Nat.casesOn n i q
  have hcycle : w (m+1) = w 0 := hqm
  have hedges (l : ℕ) (hl : l < m+1) : arrow T (w l) (w (l+1)) := by
    cases l with
    | zero => simpa [w, hq0] using hedge
    | succ l => exact hq l (by omega)
  let k := m + 1
  let c := ∏ j ∈ Finset.range k, RCLike.re (coefficient T (w (j+1)) (w j))
  obtain ⟨hc, hpow, -⟩ := cycle_bound hp hT (Nat.succ_pos m) w hcycle hedges
  change 0 < c at hc
  change ∀ n : ℕ, c^n ≤ RCLike.re (coefficient (T^(k*n)) i i) at hpow
  let b := RCLike.re (u i)
  have hb : 0 < b := (RCLike.pos_iff.mp (lt_of_le_of_ne (hu_pos i) hi.symm)).1
  have hmin : 0 < min b 1 := lt_min hb zero_lt_one
  have hbase : 0 < min b 1 * c := mul_pos hmin hc
  have hlow (n : ℕ) (hn : 1 ≤ n) : (min b 1 * c)^n ≤ ‖(T^(k*n)) u‖ := by
    have hdom (r : ℕ) : (u i • lp.single p i (1 : 𝕜) : Seq 𝕜 p) r ≤ u r := by
      by_cases he : r = i
      · subst r; simp [FunLike.coe_smul]
      · change u i * (lp.single p i (1 : 𝕜) : Seq 𝕜 p) r ≤ u r
        rw [lp.single_apply_ne p i _ he, mul_zero]
        exact hu_pos r
    have hle := mono_power hT (k*n) hdom i
    rw [map_smul] at hle
    have hre := RCLike.re_le_re hle
    change RCLike.re (u i * coefficient (T^(k*n)) i i) ≤ _ at hre
    rw [RCLike.mul_re, (RCLike.nonneg_iff.mp (hu_pos i)).2, zero_mul, sub_zero] at hre
    calc
      _ = (min b 1)^n * c^n := mul_pow _ _ _
      _ ≤ b * c^n := by gcongr; exact (pow_le_of_le_one hmin.le (min_le_right _ _)
        (by omega)).trans (min_le_left _ _)
      _ ≤ b * RCLike.re (coefficient (T^(k*n)) i i) := by gcongr; exact hpow n
      _ ≤ RCLike.re ((T^(k*n)) u i) := hre
      _ ≤ ‖(T^(k*n)) u i‖ := RCLike.re_le_norm _
      _ ≤ _ := lp.norm_apply_le_norm (ne_of_gt (zero_lt_one.trans_le Fact.out)) _ _
  have hk : 0 < k := Nat.succ_pos _
  have hlim' := hlim.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ k*n by nlinarith) tendsto_id)
  have bound : ∀ᶠ n : ℕ in atTop, (min b 1*c) ^ (1 / (k:ℝ)) ≤ ‖(T^(k*n)) u‖ ^ (1 / ((k*n:ℕ):ℝ))
    := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    calc
      _ = ((min b 1*c)^n) ^ (1 / ((k*n:ℕ):ℝ)) := by
        rw [← Real.rpow_natCast_mul hbase.le, Nat.cast_mul]
        congr 1
        field_simp
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hbase.le _) (hlow n hn) (by positivity)
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlim' bound))
    (Real.rpow_pos_of_pos hbase _)

end Atomic

/-- §1. Solidity of a complex linear subspace, using the pointwise modulus almost everywhere. -/
def Solid (M : Submodule ℂ H) : Prop :=
  ∀ f ∈ M, ∀ g : H, (∀ᵐ x ∂lebesgue, ‖g x‖ ≤ ‖f x‖) → g ∈ M

/-- Cutting an L² vector to a measurable set. -/
private def cut (s : Set unitInterval) (hs : MeasurableSet s) (f : H) : H :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)

private theorem cut_ae {s : Set unitInterval} (hs : MeasurableSet s) (f : H) :
    ⇑(cut s hs f) =ᵐ[lebesgue] s.indicator f :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp

private theorem disjoint_of_orthogonal {M : Submodule ℂ H} (hM : Solid M)
    {f w : H} (hf : f ∈ M) (hw : w ∈ M.orthogonal) :
    ∀ᵐ x ∂lebesgue, f x = 0 ∨ w x = 0 := by
  let S (n : ℕ) := {x : unitInterval | ‖w x‖ ≤ n * ‖f x‖}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le
    (Lp.stronglyMeasurable w).measurable.norm (measurable_const.mul (Lp.stronglyMeasurable
      f).measurable.norm)
  have hz (n : ℕ) : ∀ᵐ x ∂lebesgue, x ∈ S n → w x = 0 := by
    let g := cut (S n) (hS n) w
    have hg : g ∈ M := by
      apply hM ((n : ℂ) • f) (M.smul_mem _ hf)
      filter_upwards [cut_ae (hS n) w, Lp.coeFn_smul (n : ℂ) f] with x hx hx'
      by_cases h : x ∈ S n
      · simpa [g, hx, hx', Set.indicator_of_mem h, norm_smul] using (show ‖w x‖ ≤ (n : ℝ)
        * ‖f x‖ from h)
      · simp [g, hx, Set.indicator_of_notMem h]
    have he : inner ℂ g w = inner ℂ g g := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [cut_ae (hS n) w] with x hx
      by_cases h : x ∈ S n <;> simp [g, hx, h]
    have hzero : g = 0 := inner_self_eq_zero.mp (he.symm.trans (M.inner_right_of_mem_orthogonal hg
      hw))
    filter_upwards [cut_ae (hS n) w, Lp.coeFn_zero ℂ 2 lebesgue] with x hx h'
    intro h
    have hgw : g x = w x := hx.trans (Set.indicator_of_mem h _)
    exact hgw.symm.trans ((congrArg (fun u : H => u x) hzero).trans h')
  filter_upwards [ae_all_iff.mpr hz] with x hx
  by_cases hfx : f x = 0
  · exact Or.inl hfx
  · have hp : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
    obtain ⟨n, hn⟩ := exists_nat_ge (‖w x‖ / ‖f x‖)
    exact Or.inr (hx n ((div_le_iff₀ hp).mp hn))

private theorem orthogonal_of_disjoint {f g : H}
    (hd : ∀ᵐ x ∂lebesgue, f x = 0 ∨ g x = 0) : inner ℂ f g = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hd] with x hx
  rcases hx with hx | hx <;> simp [hx]

/-- §1. The closed ideals are precisely the functions supported on a measurable set. -/
theorem closed_ideal_support (M : Submodule ℂ H) :
    (IsClosed (M : Set H) ∧ Solid M) ↔
      ∃ s : Set unitInterval, MeasurableSet s ∧
        ∀ f : H, f ∈ M ↔ ∀ᵐ x ∂lebesgue, x ∉ s → f x = 0 := by
  constructor
  · rintro ⟨hc, hsol⟩
    let : CompleteSpace M := hc.completeSpace_coe
    let one : H := Lp.const 2 lebesgue 1
    let a := M.starProjection one
    let b := one - a
    have ha : a ∈ M := M.starProjection_apply_mem _
    have hb : b ∈ M.orthogonal := M.sub_starProjection_mem_orthogonal _
    let s := Function.support (fun x => a x)
    refine ⟨s, (Lp.stronglyMeasurable a).measurable (measurableSet_singleton (0 : ℂ)).compl,
      fun f => ⟨?_, ?_⟩⟩
    · intro hf
      filter_upwards [disjoint_of_orthogonal hsol hf hb, Lp.coeFn_sub one a,
        Lp.coeFn_const 2 lebesgue (1 : ℂ)] with x hd hsub h1
      intro hx
      have ha0 : a x = 0 := by simpa [s] using hx
      change one x = 1 at h1
      change b x = one x - a x at hsub
      have hb1 : b x = 1 := by rw [hsub, h1, ha0, sub_zero]
      exact hd.resolve_right (by rw [hb1]; exact one_ne_zero)
    · intro hf
      rw [← M.orthogonal_orthogonal]
      intro w hw
      apply orthogonal_of_disjoint
      filter_upwards [disjoint_of_orthogonal hsol ha hw, hf] with x hd hx
      rcases hd with hz | hz
      · exact Or.inr (hx (by simpa [s] using hz))
      · exact Or.inl hz
  · rintro ⟨s, hs, hM⟩
    constructor
    · apply IsSeqClosed.isClosed
      intro u f hu huf
      obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp huf).exists_seq_tendsto_ae
      apply (hM f).mpr
      filter_upwards [hφ, ae_all_iff.mpr fun n => (hM _).mp (hu n)] with x hφx hx
      intro hxs
      apply tendsto_nhds_unique hφx
      exact tendsto_const_nhds.congr (fun n => (hx (φ n) hxs).symm)
    · intro f hf g hg
      apply (hM g).mpr
      filter_upwards [(hM f).mp hf, hg] with x hx hle
      intro hxs
      exact norm_le_zero_iff.mp (by simpa [hx hxs] using hle)

/-- The norm-limit construction above also gives a positive quasinilpotent operator
with only trivial invariant closed ideals. Schaefer's example is a historical precedent
for this existence result. See [Banach Lattices and Positive Operators, Example 2,
pp. 262–264](https://link.springer.com/chapter/10.1007/978-3-642-65970-6_4). -/
theorem schaefer_example : ∃ T : Op ℂ H, LatticePositive T ∧ spectralRadius ℂ T = 0 ∧
    ∀ M : Submodule ℂ H, Solid M → ClosedInvariant T M → M = ⊥ ∨ M = ⊤ := by
  let hs := exists_stages.choose_spec
  exact ⟨limitOp hs, (limit_spec hs).2.1, (limit_quasinilpotent hs).2,
    fun M _ hM => (cyclic_iff_trivial_invariants _).mp (fun _ hx => limit_cyclic hs hx) M hM⟩

private def meanFunctional : H →L[ℂ] ℂ :=
  innerSL ℂ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top lebesgue Set.univ) (1 : ℂ) : H)

private theorem meanFunctional_apply (f : H) :
    meanFunctional f = ∫ x, f x ∂lebesgue := by
  simpa [meanFunctional] using L2.inner_indicatorConstLp_one MeasurableSet.univ
    (measure_ne_top lebesgue Set.univ) f

/-- §1. The hyperplane of functions with vanishing integral. -/
def meanZero : Submodule ℂ H where
  carrier := {f | ∫ x, f x ∂lebesgue = 0}
  zero_mem' := by change (∫ x, (0 : H) x ∂lebesgue) = 0; rw [← meanFunctional_apply, map_zero]
  add_mem' := by
    intro f g hf hg
    change (∫ x, (f + g) x ∂lebesgue) = 0
    rw [← meanFunctional_apply, map_add, meanFunctional_apply, meanFunctional_apply, hf, hg,
      zero_add]
  smul_mem' := by
    intro z f hf
    change (∫ x, (z • f : H) x ∂lebesgue) = 0
    rw [← meanFunctional_apply, map_smul, meanFunctional_apply, hf, smul_zero]

/-- §1. The integral-zero hyperplane is closed, has codimension one, and contains no nonzero
  ideal. -/
theorem meanZero_spec : IsClosed (meanZero : Set H) ∧ Module.finrank ℂ (H ⧸ meanZero) = 1 ∧
    ∀ M : Submodule ℂ H, Solid M → M ≤ meanZero → M = ⊥ := by
  have he : meanZero = meanFunctional.ker := by
    ext f
    exact (meanFunctional_apply f).symm.congr_left
  refine ⟨he ▸ meanFunctional.isClosed_ker, ?_, ?_⟩
  · have hs : Function.Surjective meanFunctional := by
      intro c
      refine ⟨Lp.const 2 lebesgue c, ?_⟩
      rw [meanFunctional_apply, integral_congr_ae (Lp.coeFn_const 2 lebesgue c)]
      change (∫ _ : unitInterval, c ∂lebesgue) = c
      rw [integral_const, probReal_univ, one_smul]
    rw [he, (LinearMap.quotKerEquivOfSurjective meanFunctional.toLinearMap hs).finrank_eq]
    exact Module.finrank_self ℂ
  · intro M hsol hle
    apply le_antisymm _ bot_le
    intro f hf
    let r : HR := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)
    have hr : ⇑r =ᵐ[lebesgue] fun x => ‖f x‖ := (Lp.memLp f).norm.coeFn_toLp
    have hg : ⇑(realInclusion r) =ᵐ[lebesgue] fun x => (‖f x‖ : ℂ) :=
      (Complex.ofRealCLM.coeFn_compLpL r).trans (hr.mono fun _ h => congrArg Complex.ofReal h)
    have hmem : realInclusion r ∈ M := by
      apply hsol f hf
      filter_upwards [hg] with x hx
      simp [hx]
    have hi : (∫ x, realInclusion r x ∂lebesgue) = 0 := hle hmem
    rw [integral_congr_ae hg, integral_complex_ofReal, Complex.ofReal_eq_zero] at hi
    have hz := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (f x))
      ((Lp.memLp f).integrable (by norm_num)).norm).mp hi
    change f = 0
    apply Lp.ext
    filter_upwards [hz, Lp.coeFn_zero ℂ 2 lebesgue] with x hx h'
    simpa [h'] using norm_eq_zero.mp hx

/-- §1. The negative compression in the cited construction obstructs coordinate positivity. -/
theorem negative_compression {d D : ℕ} (J : Fin d ↪ Fin D) {t : MatrixOp d}
    (ht : t ≠ 0) (hpos : ∀ i j, 0 ≤ entry t i j) {ε : ℝ} (hε : 0 < ε)
    {S : MatrixOp D} (hcomp : (coordMap J).adjoint.comp ((S ^ d).comp (coordMap J)) = -ε • t) :
    ¬ (∀ i j, 0 ≤ entry S i j) := by
  intro hS
  have hp (k : ℕ) (v : K D) (hv : ∀ i, 0 ≤ v i) : ∀ i, 0 ≤ (S ^ k) v i := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      intro i
      rw [pow_succ', mul_apply_eq_comp, apply_eq_sum_entry]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j) (hS i j)
  have he (i j : Fin d) : entry t i j = 0 := by
    have h := congrArg (fun A : MatrixOp d => A (basisVector j) i) hcomp
    change (coordMap J).adjoint ((S ^ d) (coordMap J (basisVector j))) i =
      ((-ε) • t : MatrixOp d) (basisVector j) i at h
    rw [coordMap_pull, coordMap_basis] at h
    have hb (r : Fin D) : 0 ≤ (basisVector (J j) : K D) r := by
      simp [basisVector, PiLp.single_apply]
      split <;> simp
    have hpos' := h ▸ hp d _ hb (J i)
    have hh : 0 ≤ -ε * (entry t i j).re := by
      simpa [entry, Complex.real_smul, smul_eq_mul] using (Complex.nonneg_iff.mp hpos').1
    apply Complex.ext
    · change (entry t i j).re = 0
      by_contra hn
      have hhpos := lt_of_le_of_ne (Complex.nonneg_iff.mp (hpos i j)).1 (Ne.symm hn)
      exact (not_lt_of_ge hh) (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε) hhpos)
    · exact (Complex.nonneg_iff.mp (hpos i j)).2.symm
  apply ht
  ext x i
  simp [apply_eq_sum_entry t x, he]


end PositiveInvariantSubspace
