/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PrimCopyA
public import LeanPool.MandelbrotLocalConnectivity.LitRenE
public import LeanPool.MandelbrotLocalConnectivity.NoSizeA

/-! # Every parabolic parameter is the root of a word

`AllCenters T` ([Lyu99, §5.1]): every superattracting parameter is the center of a word of `T`.
From this:
* `Words.word_of_chart`: every multiplier chart (hyperbolic component) is the main component of a
  word, and it tends to the root of the copy at the internal angle `0`;
* `Words.word_of_par`: a parameter with a parabolic cycle of period `p`, whose multiplier is a
  primitive `q`-th root of unity, is `T.root u` with `T.wordPeriod u = p q`; for `q ≥ 2` it is
  also on the closure of a main component of period `p`;
* `Words.par_of_word`: conversely, every root `T.root u` has such a parabolic cycle, with `p q =
  T.wordPeriod u`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.ParamFacts MLC.SatRoot
open MLC.Quad (MultChart)
open MLC.FinOrb (IsCycle Good good_of_frequently)

/--
**`T` lists all hyperbolic components, by their centers.** PROVED where used (`Tn.Sys.allCenters`)
[Lyu99, **Section 5.1**]: "Let us consider a hyperbolic component `H` of the Mandelbrot set `M₀`
centered at the superattracting parameter value `c ∈ H`. Douady and Hubbard [DH2], [D2] proved
that `H` originates a
'(little) Mandelbrot copy' `M = M_c` canonically homeomorphic to the whole set. Let `σ = σ_M : M →
M₀` be the corresponding homeomorphism. It transforms the component `H` to the domain `H₀` bounded
by the main cardioid of `M₀`, so that `σ(c) = 0`"; "All the copies `M ≠ M₀` are obtained from `M₀`
by
iterated tunings `M = c_l * … c₁ * M₀ ≡ σ_{M_l}⁻¹ ∘ … ∘ σ_{M_1}⁻¹ M₀`, where `M_k = M_{c_k}` are
maximal Mandelbrot copies"; "Let `N` stand for the full family of the little Mandelbrot copies
(not including `M₀` itself), which is naturally identified with the set of all superattracting
parameter values except 0".
So every superattracting parameter `c` is `T.comp u 0` for a word `u` in the maximal copies; `c =
0` is the empty word. (The other hypotheses on `T` do not say that `T` contains all maximal
copies; they hold also after all primitive letters are deleted from `T`.)
-/
def AllCenters (T : TuningData) : Prop :=
  ∀ (c : ℂ) (p : ℕ), 0 < p → (f c)^[p] 0 = 0 → ∃ u : List T.P, T.center u = c

/--
the facts on words used here; all but `all` are proved from, or are, hypotheses of the top theorem
-/
structure Words (T : TuningData) : Prop where
  hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4
  cyc :
    ∀ (w : List T.P) (μ : ℂ),
      ‖μ‖ < 1 →
        ∀ y : M,
          (y : ℂ) = Chart.cardioid μ → ∃ ζ, IsCycle (T.comp w y : M) (T.wordPeriod w) ζ μ
  mult : ∀ w, MultiplierMap (T.main w) (T.center w) (T.wordPeriod w)
  unif : Cusp.Uniformization
  schottky : Near.Schottky
  charts : Quad.Charts
  leau : LeauFatou
  one : RootMap.OneCycle
  bdry : RootBoundary
  all : AllCenters T

instance : (𝓝[ball (0 : ℂ) 1] (1 : ℂ)).NeBot := SatRoot.nebot_disk

/--
a limit of attracting cycles with multipliers `l k → μ` is a periodic point with multiplier `μ`
-/
lemma lim_cycle {p : ℕ} {u l : ℕ → ℂ} {r μ : ℂ} (h : ∀ k, ∃ ζ, IsCycle (u k) p ζ (l k))
    (hu : Tendsto u atTop (𝓝 r)) (hl : Tendsto l atTop (𝓝 μ)) :
    ∃ z, (f r)^[p] z = z ∧ deriv (f r)^[p] z = μ :=
  by
  choose ζ hζ using h
  obtain ⟨B, hB⟩ := (isBounded_range_of_tendsto _ hu).exists_norm_le
  obtain ⟨z, -, φ, hφ, hz⟩ :=
    tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + B)) (x := ζ)
      (fun k => by
        rw [mem_closedBall_zero_iff]
        have := (hζ k).norm_le; have := hB _ ⟨k, rfl⟩
        linarith)
  have h1 : Tendsto (fun k => (u (φ k), ζ (φ k))) atTop (𝓝 (r, z)) :=
    (hu.comp hφ.tendsto_atTop).prodMk_nhds hz
  have hc : ∀ n, Tendsto (fun k => (f (u (φ k)))^[n] (ζ (φ k))) atTop (𝓝 ((f r)^[n] z)) :=
    fun n => ((FinOrb.contDiff_iter n).continuous.tendsto (r, z)).comp h1
  refine ⟨z, tendsto_nhds_unique (hc p) (hz.congr fun k => ((hζ (φ k)).fix).symm), ?_⟩
  have h3 : Tendsto (fun k => l (φ k)) atTop (𝓝 (deriv (f r)^[p] z)) :=
    by
    rw [(FinOrb.iter_deriv r z p).deriv]
    refine
      (tendsto_finsetProd (Finset.range p) fun j _ => (hc j).const_mul 2).congr fun k => ?_
    rw [← (hζ (φ k)).mult, (FinOrb.iter_deriv _ _ p).deriv]
  exact tendsto_nhds_unique h3 (hl.comp hφ.tendsto_atTop)

lemma one_seq : ∃ l : ℕ → ℂ, (∀ k, l k ∈ ball (0 : ℂ) 1) ∧ Tendsto l atTop (𝓝 1) := by
  have h : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; simp
  exact mem_closure_iff_seq_limit.1 h

variable {T : TuningData}

namespace Words
variable (W : Words T)
include W

lemma small {s : List T.P} (hs : s ≠ []) (x : M) : ((T.comp s x : M) : ℂ) ≠ 1 / 4 := by
  obtain ⟨i, s, rfl⟩ := List.exists_cons_of_ne_nil hs
  exact W.hq i _

/-- a word is determined by the root of its copy -/
theorem root_inj {u v : List T.P} (h : T.root u = T.root v) : u = v :=
  by
  have key : ∀ {u v : List T.P}, T.root u = T.root v → u <+: v → u = v :=
    fun {u v} h ⟨s, hs⟩ => by
    subst hs
    by_cases h0 : s = []
    · rw [h0, List.append_nil]
    · exfalso
      have h1 :
        T.comp u ⟨1 / 4, quarter_mem_M⟩ = T.comp u (T.comp s ⟨1 / 4, quarter_mem_M⟩) :=
        by
        refine Subtype.ext ?_
        have : T.root (u ++ s) = (T.comp u (T.comp s ⟨1 / 4, quarter_mem_M⟩) : M) := by
          rw [TuningData.root, T.comp_append]; rfl
        rw [← this, ← h]; rfl
      exact W.small h0 _ (congrArg Subtype.val (T.comp_injective u h1)).symm
  have hu : T.comp u ⟨1 / 4, quarter_mem_M⟩ ∈ T.copy u := ⟨_, rfl⟩
  have hv : T.comp u ⟨1 / 4, quarter_mem_M⟩ ∈ T.copy v :=
    ⟨⟨1 / 4, quarter_mem_M⟩, Subtype.ext h.symm⟩
  rcases T.prefix_or_prefix hu hv with h1 | h1
  · exact key h h1
  · exact (key h.symm h1).symm

/-- the multiplier chart of the main component of a word -/
theorem chart (w : List T.P) [NeZero (T.wordPeriod w)] :
    ∃ ψ,
      MultChart (T.wordPeriod w) ψ ∧
        ψ '' ball 0 1 = T.main w ∧
          ψ 0 = T.center w ∧ Tendsto ψ (𝓝[ball 0 1] 1) (𝓝 (T.root w)) :=
  by
  classical
  obtain ⟨ψ, U, h0⟩ := W.mult w
  have hval :
    ∀ μ ∈ ball (0 : ℂ) 1,
      ∀ y : M,
        (y : ℂ) = Chart.cardioid μ →
          ψ μ = (T.comp w y : M) ∧ ∃ ζ, IsCycle (ψ μ) (T.wordPeriod w) ζ μ :=
    fun μ hμ y hy => by
    have h1 := mem_ball_zero_iff.1 hμ
    obtain ⟨ζ, h2⟩ := W.cyc w μ h1 y hy
    have h3 : ((T.comp w y : M) : ℂ) ∈ T.main w :=
      ⟨_,
        ⟨y, by change (y : ℂ) ∈ Card; rw [PrimCopy.card_eq, hy]; exact ⟨μ, hμ, rfl⟩,
          rfl⟩,
        rfl⟩
    have h4 : MLC.mult (T.wordPeriod w) (T.comp w y : M) ζ = μ := by
      rw [NoSize.mult_eq]; exact h2.mult
    have h5 := h0 _ h3 ζ h2.fix (by rw [h4]; exact h1)
    rw [h4] at h5
    exact ⟨h5, ζ, h5 ▸ h2⟩
  refine
    ⟨ψ,
      multChart_of U.diff U.inj fun l hl =>
        (hval l hl ⟨_, cardioid_mem (mem_ball_zero_iff.1 hl).le⟩ rfl).2,
      U.image, U.zero, ?_⟩
  let g : ℂ → M := fun l =>
    if h : Chart.cardioid l ∈ M then ⟨_, h⟩ else ⟨1 / 4, quarter_mem_M⟩
  have hg : ∀ l ∈ ball (0 : ℂ) 1, ((g l : M) : ℂ) = Chart.cardioid l := fun l hl => by
    simp only [g, cardioid_mem (mem_ball_zero_iff.1 hl).le, dite_true]
  have h2 : Tendsto g (𝓝[ball 0 1] 1) (𝓝 ⟨1 / 4, quarter_mem_M⟩) :=
    by
    rw [tendsto_subtype_rng]
    have h3 : Chart.cardioid 1 = 1 / 4 := by simp only [Chart.cardioid]; norm_num
    have h4 :=
      (Chart.cardioid_diff.continuous.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ball (0 : ℂ) 1))
    rw [h3] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl using (hg l hl).symm
  have h3 :
    Tendsto (fun l => ((T.comp w (g l) : M) : ℂ)) (𝓝[ball 0 1] 1) (𝓝 (T.root w)) :=
    (continuous_subtype_val.tendsto _).comp
      (((continuous_comp T w).tendsto _).comp h2)
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl using (hval l hl _ (hg l hl)).1.symm

/-- **Every multiplier chart is that of a word.** Here `AllCenters` is used. -/
theorem word_of_chart {n : ℕ} [NeZero n] {ψ : ℂ → ℂ} (h : MultChart n ψ) :
    ∃ u : List T.P,
      T.wordPeriod u = n ∧
        ψ '' ball 0 1 = T.main u ∧ Tendsto ψ (𝓝[ball 0 1] 1) (𝓝 (T.root u)) :=
  by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨ζ, hζ⟩ := multChart_cycle h h0
  obtain ⟨u, hu⟩ := W.all (ψ 0) n hζ.pos (NoSize.zero_of_deriv hζ.fix hζ.mult)
  have := neZero_word T u
  obtain ⟨χ, h1, h2, h3, h4⟩ := W.chart u
  obtain ⟨ζ', hζ'⟩ := multChart_cycle h1 h0
  have hp : T.wordPeriod u = n :=
    attP_unique (c := ψ 0) ⟨ζ', 0, by rw [← hu, ← h3]; exact hζ', by simp⟩
      ⟨ζ, 0, hζ, by simp⟩
  have key : EqOn ψ χ (ball 0 1) :=
    charts_agree isOpen_ball (convex_ball _ _).isPreconnected subset_rfl h.diff h1.diff
      (fun l hl => multChart_cycle h hl)
      (fun l hl => by have := multChart_cycle h1 hl; rwa [hp] at this) h0
      (hu.symm.trans h3.symm)
  refine ⟨u, hp, by rw [key.image_eq, h2], h4.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with l hl using (key hl).symm

omit W in
lemma cluster_eq {ψ : ℂ → ℂ} {r a : ℂ} (h : MapClusterPt r (𝓝[ball (0 : ℂ) 1] 1) ψ)
    (h' : Tendsto ψ (𝓝[ball 0 1] 1) (𝓝 a)) : r = a :=
  by
  have h1 : ClusterPt r (𝓝 a) := ClusterPt.mono h h'
  exact eq_of_nhds_neBot h1

/-- a parabolic parameter of multiplier `1` is the value at `1` of a chart -/
lemma cluster_one {r y : ℂ} {p : ℕ} [NeZero p] (h : IsCycle r p y 1) :
    ∃ ψ, MultChart p ψ ∧ MapClusterPt r (𝓝[ball (0 : ℂ) 1] 1) ψ :=
  by
  obtain ⟨ψ, h1, h2⟩ := W.bdry r y p h
  refine ⟨ψ, h1, ?_⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 h2
  choose l hl hlu using hu
  obtain ⟨μ, hμ, φ, hφ, hlφ⟩ :=
    tendsto_subseq_of_bounded (isBounded_ball (x := (0 : ℂ)) (r := 1)) hl
  rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hμ
  have hu' : Tendsto (fun k => ψ (l (φ k))) atTop (𝓝 r) :=
    (hlim.comp hφ.tendsto_atTop).congr fun k => (hlu (φ k)).symm
  obtain ⟨z, hz, hd⟩ := lim_cycle (fun k => multChart_cycle h1 (hl (φ k))) hu' hlφ
  obtain ⟨i, rfl⟩ :=
    W.one r y 1 p 1 h one_pos IsPrimitiveRoot.one z p h.pos hz (by rw [hd]; exact hμ)
  have h3 : μ = 1 := by rw [← hd]; exact (h.hasDerivAt one_ne_zero (h.mem i)).deriv
  subst h3
  have h4 : Tendsto (fun k => l (φ k)) atTop (𝓝[ball (0 : ℂ) 1] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hlφ, Eventually.of_forall fun k => hl (φ k)⟩
  exact MapClusterPt.of_comp h4 (Tendsto.mapClusterPt hu')

/-- **A parabolic parameter is the root of a word.** -/
theorem word_of_par {r y l : ℂ} {p q : ℕ} (h : IsCycle r p y l) (hq : 0 < q)
    (hl : IsPrimitiveRoot l q) :
    ∃ u : List T.P,
      T.wordPeriod u = p * q ∧
        T.root u = r ∧
          (2 ≤ q → ∃ v : List T.P, T.wordPeriod v = p ∧ r ∈ closure (T.main v)) :=
  by
  have : NeZero p := ⟨h.pos.ne'⟩
  rcases (show q = 1 ∨ 2 ≤ q by omega) with rfl | hq2
  · have hl1 : l = 1 := by simpa using hl.pow_eq_one
    subst hl1
    obtain ⟨ψ, h1, h2⟩ := W.cluster_one h
    obtain ⟨u, h3, -, h4⟩ := W.word_of_chart h1
    exact ⟨u, by rw [h3, mul_one], (cluster_eq h2 h4).symm, fun h => by omega⟩
  · have : NeZero (p * q) := ⟨Nat.mul_ne_zero h.pos.ne' hq.ne'⟩
    have h1 : ‖l‖ = 1 := hl.norm'_eq_one hq.ne'
    have h2 : l ≠ 1 := hl.ne_one (by omega)
    have hδ : 0 < ‖l - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
    obtain ⟨ρ, hρ⟩ :=
      Quad.exists_rad_nine (Crit.prop26 W.unif) (Crit.cor42 W.unif W.schottky)
        (Crit.prop44 W.unif W.schottky) (Crit.prop51 W.unif) (Crit.prop52 W.unif) _ hδ
    obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle h
    have hlρ : l ∈ ball l ρ := mem_ball_self hρ.pos
    have P := Quad.prop_9_2 W.charts hρ p h1 le_rfl
    obtain ⟨Ψ, h3, h4⟩ := P.1 r B (by rw [hB]; exact hlρ)
    rw [hB] at h4
    have han : AnalyticAt ℂ Ψ l := h3.diff.analyticAt (isOpen_ball.mem_nhds hlρ)
    have hG : Good Ψ p l :=
      good_of_frequently han h2
        (Eventually.frequently
          (by
            filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hlρ)] with y hy
            obtain ⟨B, hB⟩ := h3.mult y hy
            have := isCycle_of_cycle B 0; rw [hB] at this; exact ⟨_, this⟩))
    obtain ⟨ψ', hA⟩ :=
      (exists_attached W.leau W.charts hq2 hl han
          (Koebe.deriv_ne_zero_of_injOn isOpen_ball h3.diff h3.inj hlρ) hG).1
    rw [h4] at hA
    obtain ⟨u, h5, -, h6⟩ := W.word_of_chart hA.chart
    refine ⟨u, h5, (cluster_eq hA.root h6).symm, fun _ => ?_⟩
    obtain ⟨ψ, h7, h8⟩ := P.2.2.2.1 Ψ h3
    obtain ⟨v, h9, h10, -⟩ := W.word_of_chart h7
    refine ⟨v, h9, ?_⟩
    have a1 : ContinuousWithinAt Ψ (ball 0 1 ∩ ball l ρ) l :=
      (h3.diff.continuousOn l hlρ).mono inter_subset_right
    have a2 : l ∈ closure (ball (0 : ℂ) 1 ∩ ball l ρ) :=
      by
      rw [inter_comm]
      exact
        isOpen_ball.inter_closure
          ⟨hlρ, by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, h1]⟩
    have a3 := a1.mem_closure_image a2
    rw [h4, h8.image_eq] at a3
    exact h10 ▸ closure_mono (image_mono inter_subset_left) a3

/--
**The root of a word is a parabolic parameter**, and the period of the word is the ray period `p q`.
-/
theorem par_of_word (u : List T.P) :
    ∃ (p q : ℕ) (y l : ℂ),
      IsCycle (T.root u) p y l ∧ 0 < q ∧ IsPrimitiveRoot l q ∧ T.wordPeriod u = p * q :=
  by
  have := neZero_word T u
  obtain ⟨ψ, h1, -, -, h2⟩ := W.chart u
  obtain ⟨l, hl, hl1⟩ := one_seq
  have hu : Tendsto (fun k => ψ (l k)) atTop (𝓝 (T.root u)) :=
    h2.comp (tendsto_nhdsWithin_iff.2 ⟨hl1, Eventually.of_forall hl⟩)
  obtain ⟨y, hy, hd⟩ := lim_cycle (fun k => multChart_cycle h1 (hl k)) hu hl1
  have hn : 0 < T.wordPeriod u := NeZero.pos _
  have hyp : Function.IsPeriodicPt (f (T.root u)) (T.wordPeriod u) y := hy
  obtain ⟨e, he⟩ := hyp.minimalPeriod_dvd
  set p := Function.minimalPeriod (f (T.root u)) y with hp
  have hyd : (f (T.root u))^[p] y = y := Function.iterate_minimalPeriod
  have h3 : deriv (f (T.root u))^[p] y ^ e = 1 := by rw [← deriv_pow hyd, ← he]; exact hd
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at he; omega
  have hq : 0 < orderOf (deriv (f (T.root u))^[p] y) :=
    orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨e, he0, h3⟩)
  have C : IsCycle (T.root u) p y (deriv (f (T.root u))^[p] y) :=
    ⟨hyp.minimalPeriod_pos hn, hp.symm, rfl⟩
  obtain ⟨v, a1, a2, -⟩ := W.word_of_par C hq (IsPrimitiveRoot.orderOf _)
  exact ⟨p, _, y, _, C, hq, IsPrimitiveRoot.orderOf _, by rw [← a1, W.root_inj a2]⟩

end Words
end MLC.LitRen
