/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.FullLineGraphTransport
public import LeanPool.HalflineCapacityBounds.PositiveInteriorBumps
public import LeanPool.HalflineCapacityBounds.StrongL2Mollification
public import LeanPool.HalflineCapacityBounds.WeakDerivativeTranslation
public import LeanPool.HalflineCapacityBounds.WeakDerivativeCutoff

/-! Weak Derivative Graph Converse for the accepted finite-energy statements. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution
namespace CXS6105f.DirichletCore

lemma interval_support_abs_bound {U : ℝ → ℂ} {a b M : ℝ}
    (ha : -M ≤ a) (hb : b ≤ M) (hz : ∀ x, x ∉ Ioo a b → U x = 0) :
    ∀ x, M < |x| → U x = 0 := by
  intro x hx
  apply hz x
  intro hi
  have habs : |x| ≤ M := abs_le.mpr ⟨ha.trans hi.1.le, hi.2.le.trans hb⟩
  exact not_lt_of_ge habs hx

/-- A compact interior genuine L2 weak pair belongs to the unchanged graph,
by SAME-kernel strong L2 smoothing and proved uniform weighted error control. -/
theorem compact_weak_pair_mem_dirichletGraph
    {U V : ℝ → ℂ} (hU : MemLp U 2 volume) (hV : MemLp V 2 volume)
    (hweak : FullLineWeakDerivative U V)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hz : ∀ x, x ∉ Ioo a b → U x = 0) :
    ∃ W : FL2, (∀ᵐ x ∂volume, W x = x • U x) ∧
      (fullLineRestrictLp (hU.toLp U), fullLineRestrictLp W,
        fullLineRestrictLp (hV.toLp V)) ∈ dirichletGraph := by
  let c : ℝ := min (a/2) 1
  have hc : 0 < c := lt_min (by linarith) zero_lt_one
  let φ : ℕ → ContDiffBump (0 : ℝ) := smallBump c hc
  let f : ℕ → ℝ → ℂ := fun n => (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] U
  let d : ℕ → ℝ → ℂ := fun n => (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] V
  have hε (n : ℕ) : 0 < (φ n).rOut ∧ (φ n).rOut ≤ a/2 ∧ (φ n).rOut ≤ 1 :=
    ⟨smallBump_rOut_pos c hc n, (smallBump_rOut_le c hc n).trans (min_le_left _ _),
      (smallBump_rOut_le c hc n).trans (min_le_right _ _)⟩
  have hf (n : ℕ) : MemLp (f n) 2 volume := bump_convolution_memLp_fun (φ n) hU
  have hd (n : ℕ) : MemLp (d n) 2 volume := bump_convolution_memLp_fun (φ n) hV
  let M : ℝ := max |a| |b| + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMa : -M ≤ a := by
    have h := le_max_left |a| |b|
    have h' := neg_abs_le a
    dsimp [M]
    linarith
  have hMb : b ≤ M := by
    have h := le_max_right |a| |b|
    have h' := le_abs_self b
    dsimp [M]
    linarith
  have hsU : ∀ᵐ x ∂volume, M < |x| → U x = 0 :=
    Eventually.of_forall (interval_support_abs_bound hMa hMb hz)
  have hsf (n : ℕ) : ∀ᵐ x ∂volume, M < |x| → f n x = 0 := by
    have hnz := convolution_zero_outside_interval U ((φ n).normed volume) a b
      (φ n).rOut (smallBump_normed_zero_outside c hc n) hz
    have hleft : -M ≤ a-(φ n).rOut := by
      have h := neg_abs_le a
      have hm := le_max_left |a| |b|
      dsimp [M]
      linarith [(hε n).2.2]
    have hright : b+(φ n).rOut ≤ M := by
      have h := le_abs_self b
      have hm := le_max_right |a| |b|
      dsimp [M]
      linarith [(hε n).2.2]
    exact Eventually.of_forall (interval_support_abs_bound hleft hright hnz)
  let hW := compact_weighted_memLp hU hM hsU
  let hwf : ∀ n, MemLp (fun x => x • f n x) 2 volume :=
    fun n => compact_weighted_memLp (hf n) hM (hsf n)
  have ht : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hU.toLp U)) :=
    bumpMollifiedL2Fun_tendsto φ (smallBump_rOut_tendsto c hc) hU
  have hdt : Tendsto (fun n => (hd n).toLp (d n)) atTop (𝓝 (hV.toLp V)) :=
    bumpMollifiedL2Fun_tendsto φ (smallBump_rOut_tendsto c hc) hV
  have hwt : Tendsto (fun n => (hwf n).toLp (fun x => x • f n x)) atTop
      (𝓝 (hW.toLp (fun x => x • U x))) :=
    compact_weighted_tendsto hf hU hM hsf hsU ht
  refine ⟨hW.toLp (fun x => x • U x), MemLp.coeFn_toLp hW, ?_⟩
  apply dirichletGraph_of_fullLine_limits ht hwt hdt
  apply Eventually.of_forall
  intro n
  obtain ⟨g,hg,h0,h1,h2⟩ := weak_derivative_mollified_has_core_graph
    (hU.locallyIntegrable (by norm_num)) hweak ((φ n).normed volume)
    (φ n).hasCompactSupport_normed (φ n).contDiff_normed
    a b (φ n).rOut (by linarith [(hε n).2.1])
    (by linarith [(hε n).1]) (smallBump_normed_zero_outside c hc n) hz
  have he0 : fullLineRestrictLp ((hf n).toLp (f n)) = g.1 := by
    apply Lp.ext
    filter_upwards [fullLineRestrictLp_coeFn ((hf n).toLp (f n)),
      ae_restrict_of_ae (MemLp.coeFn_toLp (hf n)), h0] with x hx hy hz
    exact hx.trans (hy.trans hz.symm)
  have he1 : fullLineRestrictLp ((hwf n).toLp (fun x => x • f n x)) = g.2.1 := by
    apply Lp.ext
    filter_upwards [fullLineRestrictLp_coeFn ((hwf n).toLp (fun x => x • f n x)),
      ae_restrict_of_ae (MemLp.coeFn_toLp (hwf n)), h1] with x hx hy hz
    exact hx.trans (hy.trans hz.symm)
  have he2 : fullLineRestrictLp ((hd n).toLp (d n)) = g.2.2 := by
    apply Lp.ext
    filter_upwards [fullLineRestrictLp_coeFn ((hd n).toLp (d n)),
      ae_restrict_of_ae (MemLp.coeFn_toLp (hd n)), h2] with x hx hy hz
    exact hx.trans (hy.trans hz.symm)
  have he : (fullLineRestrictLp ((hf n).toLp (f n)),
      fullLineRestrictLp ((hwf n).toLp (fun x => x • f n x)),
      fullLineRestrictLp ((hd n).toLp (d n))) = g := by
    exact Prod.ext he0 (Prod.ext he1 he2)
  rw [he]
  exact subset_closure hg

/-- Removing only the infinity cutoff preserves the positive support gap.
All three limits are proved, including the genuine χ'U derivative error. -/
theorem positive_gap_weak_pair_mem_dirichletGraph
    {U V : ℝ → ℂ} (hU : MemLp U 2 volume) (hV : MemLp V 2 volume)
    (hW : MemLp (fun x => x • U x) 2 volume)
    (hweak : FullLineWeakDerivative U V)
    (a : ℝ) (ha : 0 < a) (hgap : ∀ x, x ≤ a → U x = 0) :
    (fullLineRestrictLp (hU.toLp U),
      fullLineRestrictLp (hW.toLp (fun x => x • U x)),
      fullLineRestrictLp (hV.toLp V)) ∈ dirichletGraph := by
  apply dirichletGraph_of_fullLine_limits (infinityCutoff_smul_tendsto hU)
    (infinityCutoff_weighted_tendsto hW) (infinityCutoffDerivative_tendsto hU hV)
  obtain ⟨N,hN⟩ := exists_nat_gt a
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hab : a ≤ 2 * cutoffScale n := by dsimp [cutoffScale]; linarith
  obtain ⟨W,hWe,hg⟩ := compact_weak_pair_mem_dirichletGraph
    (infinityCutoff_smul_memLp hU (cutoffScale n))
    (infinityCutoffDerivative_memLp hU hV (cutoffScale n) (cutoffScale_pos n))
    (infinityCutoff_fullLineWeakDerivative hU hV hweak (cutoffScale n))
    a (2*cutoffScale n) ha hab
    (infinityCutoff_state_compact_gap (cutoffScale_pos n) a U hgap)
  have he : W = (infinityCutoff_weighted_memLp hW (cutoffScale n)).toLp
      (fun x => x • (infinityCutoff (cutoffScale n) x • U x)) := by
    apply Lp.ext
    filter_upwards [hWe, MemLp.coeFn_toLp (infinityCutoff_weighted_memLp hW (cutoffScale n))]
      with x hx hy
    exact hx.trans hy.symm
  simpa only [he] using hg

lemma zeroExtend_weighted_ae (F W : HL2)
    (hw : ∀ᵐ x ∂HalflineGround.halfline, W x = x • F x) :
    zeroExtend W =ᵐ[volume] (fun x => x • zeroExtend F x) := by
  change ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), W x = x • F x at hw
  rw [ae_restrict_iff' measurableSet_Ioi] at hw
  filter_upwards [hw] with x hx
  by_cases hp : x ∈ Ioi (0 : ℝ)
  · simp only [zeroExtend, indicator_of_mem hp]
    exact hx hp
  · simp [zeroExtend,hp]

/-- The central unchanged-domain converse: a literal zero extension with a
 genuine full-line L2 weak derivative and finite coordinate resource belongs
 to the closure of the ORIGINAL positive compact-C1 weighted core. -/
theorem zeroExtend_weak_derivative_mem_dirichletGraph
    (F W : HL2) (V : FL2)
    (hw : ∀ᵐ x ∂HalflineGround.halfline, W x = x • F x)
    (hweak : FullLineWeakDerivative (zeroExtend F) (fun x => V x)) :
    (F, W, fullLineRestrictLp V) ∈ dirichletGraph := by
  let U : ℝ → ℂ := zeroExtend F
  have hU : MemLp U 2 volume := zeroExtend_memLp F
  have hV : MemLp (fun x => V x) 2 volume := Lp.memLp V
  have hW : MemLp (fun x => x • U x) 2 volume :=
    (zeroExtend_memLp W).ae_eq (zeroExtend_weighted_ae F W hw)
  let δ : ℕ → ℝ := fun n => (smallBump 1 zero_lt_one n).rOut
  have hδ : Tendsto δ atTop (𝓝 0) := smallBump_rOut_tendsto 1 zero_lt_one
  have ht := (tendsto_rightTranslate_toLp hU).comp hδ
  have hwt := (tendsto_weighted_rightTranslate_toLp hU hW).comp hδ
  have hvt := (tendsto_rightTranslate_toLp hV).comp hδ
  have hg : (fullLineRestrictLp (hU.toLp U),
      fullLineRestrictLp (hW.toLp (fun x => x • U x)),
      fullLineRestrictLp (hV.toLp (fun x => V x))) ∈ dirichletGraph := by
    apply dirichletGraph_of_fullLine_limits ht hwt hvt
    apply Eventually.of_forall
    intro n
    apply positive_gap_weak_pair_mem_dirichletGraph
      (rightTranslate_memLp hU (δ n)) (rightTranslate_memLp hV (δ n))
      (weighted_rightTranslate_memLp hU hW (δ n)) (hweak.translate (δ n))
      (δ n) (smallBump_rOut_pos 1 zero_lt_one n)
      (rightTranslate_zeroExtend_before F (δ n))
  have heU : hU.toLp U = zeroExtendLp F := rfl
  have heW : hW.toLp (fun x => x • U x) = zeroExtendLp W := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp hW).trans
      ((zeroExtend_weighted_ae F W hw).symm.trans (zeroExtendLp_coeFn W).symm)
  have heV : hV.toLp (fun x => V x) = V := Lp.toLp_coeFn V hV
  simpa only [heU,heW,heV,fullLineRestrict_zeroExtend] using hg

/-- Exact maximal zero-extension weak-domain characterization of the
UNCHANGED weighted compact-core closure. H1_0 identification is separate. -/
theorem dirichletGraph_iff_zeroExtend_weak_derivative (g : GraphPoint) :
    g ∈ dirichletGraph ↔
      (∀ᵐ x ∂HalflineGround.halfline, g.2.1 x = x • g.1 x) ∧
      FullLineWeakDerivative (zeroExtend g.1) (zeroExtend g.2.2) := by
  constructor
  · intro hg
    exact ⟨graph_weighted_component hg, graph_zeroExtend_fullLineWeakDerivative hg⟩
  · rintro ⟨hw,hd⟩
    have hd' := hd.congr_ae (EventuallyEq.refl _ _)
      (zeroExtendLp_coeFn g.2.2).symm
    simpa only [fullLineRestrict_zeroExtend] using
      zeroExtend_weak_derivative_mem_dirichletGraph g.1 g.2.1 (zeroExtendLp g.2.2) hw hd'



end CXS6105f.DirichletCore
