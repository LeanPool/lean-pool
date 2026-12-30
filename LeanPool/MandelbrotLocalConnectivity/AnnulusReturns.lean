/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Annulus
public import LeanPool.MandelbrotLocalConnectivity.LoopNil
public import LeanPool.MandelbrotLocalConnectivity.Final

/-! # `SmallReturns` for the satellite copies [Jas26b, Proposition 3.1]

`smallReturns`: the statement `MLC.SmallReturns` of `MLC/LoopNil.lean` for every continued
multiplier `CopyMult`. The argument of the paper that is proved here is that the continued cycle
meets the small filled
Julia set (`cycle_meets`): this is open and closed in the parameter. For the parent the paper
repeats the argument; here it follows from the nesting of the small filled Julia sets.

ACCEPTED hypotheses, besides those of `MLC/Annulus.lean`: `Prim.SmallJuliaSets`, `DiskChoice`
([DH85], [Haï98]), `WakeCycle` ([Mil00b]), `SatFam.SatLink`, `Boettcher`, connectedness of `M`. -/

@[expose] public section

open Set Filter Topology Complex Metric
open scoped Real

namespace MLC.Annul
open MLC.Bound MLC.Harnack MLC.Pseudo MLC.ArmLoop MLC.SatFam
open MLC.ArcOrder (Boettcher VertexRays)

/-! ## 22. The cycle meets `K` -/

/-- **The disks of the renormalization and their continuous choice.** PROVED where used
(`Tn.Sys.disks`): [DH85, Chapter V, §1], [Haï98, Théorème 6(b), Proposition 10.1.7 and §10.3], as
quoted in [Jas26b, proof of
Proposition 3.1(a)]; for the empty word `D = {G_c < 1}`, `D' = f_c⁻¹(D)`. At a parameter `T.comp w
y₀` of a satellite copy other than its root, `fⁿ` has a quadratic-like restriction `D' → D` with
filled Julia set `𝒦 w y₀`, and the disks can be chosen near `y₀` so that `D'` depends continuously
on the parameter (at `y₀`: compact subsets of `D' y₀` stay inside, and `D'` stays in any
neighborhood of
the closure of `D' y₀`). -/
def DiskChoice (T : TuningData) (𝒦 : List T.P → M → Set ℂ) : Prop :=
  ∀ w, (∀ j ∈ w, T.satellite j) → ∀ y₀ : M, Prim.OffRoot T w y₀ → ∃ D' D : M → Set ℂ,
    (∀ᶠ y in 𝓝 y₀, QuadLike (f (T.comp w y : M))^[T.wordPeriod w] (D' y) (D y) (𝒦 w y)) ∧
    (∀ C, IsCompact C → C ⊆ D' y₀ → ∀ᶠ y in 𝓝 y₀, C ⊆ D' y) ∧ (∀ O, IsOpen O → closure (D' y₀)
        ⊆ O → ∀ᶠ y in 𝓝 y₀, D' y ⊆ O)

/-- **The continued cycle and its rays.** PROVED where used (`ParamFacts.wakeCycle`): [Mil00b,
Theorem 1.2, Lemma 2.7, Remark 6.4, Corollary 9.2], as quoted in [Jas26b, proof of Proposition
3.1(b)]. Let `n` be the period of
the satellite word `w` and `i` a satellite, attached to `T.main w` at the internal angle `rot i`
with denominator `p`. The cycle of period `n` that is attracting in `T.main w` near the root of
the copy
`w ++ [i]` continues over the copy as a single-valued holomorphic function (`x` is one of its
points). Off the root it is repelling, and `p` external rays land at each of its points, permuted
by `f_cⁿ`
with rotation number `rot i`. `Φ c` is the inverse Böttcher coordinate of `f_c`. That the cycle
meets the small filled Julia set is NOT part of the statement. -/
def WakeCycle (T : TuningData) (rot : T.P → ℝ) (Φ : ℂ → ℂ → ℂ) : Prop :=
  ∀ w i, (∀ j ∈ w, T.satellite j) → T.satellite i → ∃ (x : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧
      Subtype.val '' T.copy (w ++ [i]) ⊆ U ∧ DifferentiableOn ℂ x U ∧
    (∀ c ∈ U, (f c)^[T.wordPeriod w] (x c) = x c) ∧ T.root (w ++ [i]) ∈ closure (T.main w) ∧
    (∀ᶠ c in 𝓝 (T.root (w ++ [i])), c ∈ T.main w → FinOrb.IsCycle c (T.wordPeriod w) (x c)
        (deriv (f c)^[T.wordPeriod w] (x c)) ∧ ‖deriv (f c)^[T.wordPeriod w] (x c)‖ < 1) ∧
    ∀ c ∈ Subtype.val '' T.copy (w ++ [i]), c ≠ T.root (w ++ [i]) → 1 < ‖deriv (f c)^[T.wordPeriod
        w] (x c)‖ ∧
      ∀ a : ℤ, rot i = a / T.period i → ∀ j : ℕ, ∃ th, VertexRays (T.period i) (T.wordPeriod w)
          a ((f c)^[j] (x c)) (Φ c) th

/-- a point of the closure of `U'` whose image is in `U` is in `U'` -/
lemma ql_closure {g : ℂ → ℂ} (hg : Continuous g) {U' U K : Set ℂ} (H : QuadLike g U' U K) {v : ℂ}
    (hv : v ∈ closure U') (h : g v ∈ U) : v ∈ U' := by
  obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds (H.disk.1.mem_nhds h)
  have h2 := (H.proper C hCU hCc).isClosed
  have h3 : v ∈ closure (U' ∩ g ⁻¹' C) := by
    rw [mem_closure_iff_nhds] at hv ⊢
    intro t ht
    obtain ⟨z, hz1, hz2⟩ := hv (t ∩ g ⁻¹' C) (inter_mem ht (hg.continuousAt hC))
    exact ⟨z, hz1.1, hz2, hz1.2⟩
  rw [h2.closure_eq] at h3
  exact h3.1

lemma cont_iter2 (k : ℕ) : Continuous fun p : ℂ × ℂ => (f p.1)^[k] p.2 := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    unfold f at ih ⊢
    exact (ih.pow 2).add continuous_fst

section
variable {T : TuningData} {𝒦 : List T.P → M → Set ℂ} (hD : DiskChoice T 𝒦) {w : List T.P}
    (hw : ∀ j ∈ w, T.satellite j) {y₀ : M} (ho : Prim.OffRoot T w y₀)
include hD hw ho

/-- "a limit point of the cycle cannot lie on `∂V'`, since its image would leave `V'`": limits of
points of the small filled Julia sets lie in the small filled Julia set. -/
lemma mem_of_tendsto {ι : Type*} {l : Filter ι} {y : ι → M} {u : ι → ℂ} {u₀ : ℂ}
    (hy : Tendsto y l (𝓝 y₀)) (hu : Tendsto u l (𝓝 u₀)) (h : ∃ᶠ i in l, u i ∈ 𝒦 w (y i)) :
    u₀ ∈ 𝒦 w y₀ := by
  obtain ⟨D', D, h1, -, h3⟩ := hD w hw y₀ ho
  have H := h1.self_of_nhds
  set g := (f (T.comp w y₀ : M))^[T.wordPeriod w] with hg
  have hgc : Continuous g := (f_iter_diff _ _).continuous
  have hcl : ∀ k, g^[k] u₀ ∈ closure (D' y₀) := fun k => by
    by_contra hk
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hk
    have h4 : closure (D' y₀) ⊆ (closedBall (g^[k] u₀) (ε / 2))ᶜ := fun v hv hv' => hb
        (closedBall_subset_ball (by linarith) hv') hv
    have h5 := h3 _ isClosed_closedBall.isOpen_compl h4
    have h6 : Tendsto (fun i => ((f (T.comp w (y i) : M))^[T.wordPeriod w])^[k] (u i)) l (𝓝 (g^[k]
        u₀)) := by
      have t1 : Tendsto (fun i => (((T.comp w (y i) : M) : ℂ), u i)) l (𝓝 ((T.comp w y₀ : M), u₀))
          :=
        ((continuous_subtypeVal.comp (T.continuous_comp w)).continuousAt.tendsto.comp
            hy).prodMk_nhds hu
      have := ((cont_iter2 (T.wordPeriod w * k)).tendsto _).comp t1
      simp only [Function.comp_def, Function.iterate_mul] at this
      exact this
    obtain ⟨i, a1, ⟨a2, a3⟩, a4⟩ := (h.and_eventually ((hy.eventually (h1.and h5)).and
        (h6.eventually (ball_mem_nhds _ (half_pos hε))))).exists
    rw [a2.filled] at a1
    exact a3 (a1 k) (ball_subset_closedBall a4)
  rw [H.filled]
  intro k
  exact ql_closure hgc H (hcl k) (H.sub (by have := hcl (k + 1); rwa
      [Function.iterate_succ_apply'] at this))

/-- "it tests finitely many iterates in the smaller disk": a fixed point of `fⁿ` in the small
filled Julia set stays there when the parameter moves a little. -/
lemma eventually_mem {u : M → ℂ} (hu : ContinuousAt u y₀) (hfix : ∀ᶠ y in 𝓝 y₀, (f (T.comp w y :
    M))^[T.wordPeriod w] (u y) = u y) (h : u y₀ ∈ 𝒦 w y₀) : ∀ᶠ y in 𝓝 y₀, u y ∈ 𝒦 w y := by
  obtain ⟨D', D, h1, h2, -⟩ := hD w hw y₀ ho
  have H := h1.self_of_nhds
  obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds (H.disk'.1.mem_nhds (H.sub_U h))
  filter_upwards [h1, h2 C hCc hCU, hu hC, hfix] with y a1 a2 a3 a4
  rw [a1.filled]
  intro k
  rw [Function.iterate_fixed a4]
  exact a2 a3

end

end MLC.Annul

namespace MLC.Annul
open MLC.Bound MLC.Harnack MLC.Pseudo MLC.ArmLoop MLC.SatFam
open MLC.ArcOrder (Boettcher VertexRays)

variable {T : TuningData} {𝒦 : List T.P → M → Set ℂ} {rot : T.P → ℝ} {Φ : ℂ → ℂ → ℂ}

lemma wordPeriod_pos (w : List T.P) : 0 < T.wordPeriod w := by
  unfold TuningData.wordPeriod
  refine List.prod_pos fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  have := T.two_le_period i; omega

lemma offRoot_snoc [T.Quarter] (w : List T.P) (i : T.P) (t : M) : Prim.OffRoot T w (T.τ i t) :=
    .inr (.inl (T.quarter_notMem i t))

lemma exists_frequently {α : Type*} {l : Filter α} {n : ℕ} {q : ℕ → α → Prop} (h : ∃ᶠ x in l,
    ∃ j < n, q j x) : ∃ j < n, ∃ᶠ x in l, q j x := by
  by_contra! hc
  refine h ?_
  have h1 : ∀ᶠ x in l, ∀ j ∈ Finset.range n, ¬ q j x := (Filter.eventually_all_finset _).2 fun j
      hj => hc j (Finset.mem_range.1 hj)
  filter_upwards [h1] with x hx
  rintro ⟨j, hj, hq⟩; exact hx j (Finset.mem_range.2 hj) hq
/-- **"The cycle meets `K`"** [Jas26b, Proposition 3.1(b)], over the whole copy `w ++ [i]`, its
root included. In the paper the argument starts at the center of `T.main w` and runs along a
radius; here it starts
at parameters of `T.main w` near the root of the copy, where the cycle attracts the critical orbit
(Fatou), which stays in the small filled Julia set. -/
theorem cycle_meets [T.Quarter] (hM : IsPreconnected M) (S : Prim.SmallJuliaSets T 𝒦)
    (hD : DiskChoice T 𝒦) {w : List T.P} {i : T.P} (hw : ∀ j ∈ w, T.satellite j) {x : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U)
    (hsub : Subtype.val '' T.copy (w ++ [i]) ⊆ U) (hx : DifferentiableOn ℂ x U) (hfix : ∀ c ∈ U,
        (f c)^[T.wordPeriod w] (x c) = x c) (hroot : T.root (w ++ [i]) ∈ closure (T.main w))
    (hatt : ∀ᶠ c in 𝓝 (T.root (w ++ [i])), c ∈ T.main w → FinOrb.IsCycle c (T.wordPeriod w) (x c)
        (deriv (f c)^[T.wordPeriod w] (x c)) ∧ ‖deriv (f c)^[T.wordPeriod w] (x c)‖ < 1) (t : M) :
    ∃ j < T.wordPeriod w, (f (T.comp (w ++ [i]) t : M))^[j] (x (T.comp (w ++ [i]) t : M))
        ∈ 𝒦 w (T.τ i t) := by
  have hn := wordPeriod_pos (T := T) w
  set n := T.wordPeriod w with hndef
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.1 hM
  -- the point `j` of the cycle as a function of `y`
  set u : ℕ → M → ℂ := fun j y => (f (T.comp w y : M))^[j] (x (T.comp w y : M)) with hu
  have hcop : ∀ t : M, ((T.comp (w ++ [i]) t : M) : ℂ) = T.comp w (T.τ i t) := fun t => by rw
      [Prim.comp_snoc]
  have hUt : ∀ t : M, ((T.comp w (T.τ i t) : M) : ℂ) ∈ U := fun t => by rw [← hcop]; exact hsub ⟨_,
    ⟨t, rfl⟩, rfl⟩
  have hcw : Continuous fun y : M => ((T.comp w y : M) : ℂ) := continuous_subtypeVal.comp
      (T.continuous_comp w)
  have huc : ∀ j t, ContinuousAt (u j) (T.τ i t) := fun j t => by
    have h1 : ContinuousAt x ((T.comp w (T.τ i t) : M) : ℂ) := (hx.differentiableAt (hU.mem_nhds
        (hUt t))).continuousAt
    have h2 : ContinuousAt (fun y : M => (((T.comp w y : M) : ℂ), x (T.comp w y : M))) (T.τ i t) :=
      hcw.continuousAt.prodMk (ContinuousAt.comp (g := x) (f := fun y : M => ((T.comp w y : M)
          : ℂ)) h1 hcw.continuousAt)
    exact ContinuousAt.comp (g := fun p : ℂ × ℂ => (f p.1)^[j] p.2) (cont_iter2 j).continuousAt h2
  have huf : ∀ j t, ∀ᶠ y in 𝓝 (T.τ i t), (f (T.comp w y : M))^[n] (u j y) = u j y := fun j t => by
    filter_upwards [hcw.continuousAt (hU.mem_nhds (hUt t))] with y hy
    simp only [hu]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix _ hy]
  set P : Set M := {t | ∃ j < n, u j (T.τ i t) ∈ 𝒦 w (T.τ i t)} with hP
  have hPo : IsOpen P := isOpen_iff_mem_nhds.2 fun t₀ ⟨j, hj, h⟩ => by
    have h1 := eventually_mem hD hw (offRoot_snoc w i t₀) (huc j t₀) (huf j t₀) h
    filter_upwards [(T.cont i).continuousAt.eventually h1] with t ht using ⟨j, hj, ht⟩
  have hPc : IsClosed P := isClosed_iff_frequently.2 fun t₀ h => by
    obtain ⟨j, hj, h1⟩ := exists_frequently (h : ∃ᶠ t in 𝓝 t₀, ∃ j < n, u j (T.τ i t)
        ∈ 𝒦 w (T.τ i t))
    exact ⟨j, hj, mem_of_tendsto hD hw (offRoot_snoc w i t₀) (T.cont i).continuousAt ((huc j
        t₀).tendsto.comp (T.cont i).continuousAt) h1⟩
  -- the root
  have hPr : (⟨1 / 4, quarter_mem_M⟩ : M) ∈ P := by
    set t₀ : M := ⟨1 / 4, quarter_mem_M⟩
    have e0 : T.root (w ++ [i]) = ((T.comp w (T.τ i t₀) : M) : ℂ) := hcop t₀
    have hemb : IsClosedEmbedding fun y : M => ((T.comp w y : M) : ℂ) := hcw.isClosedEmbedding
        (Subtype.val_injective.comp (T.comp_injective w))
    have h1 : T.τ i t₀ ∈ closure (Subtype.val ⁻¹' Card : Set M) := by
      have h2 : T.main w = (fun y : M => ((T.comp w y : M) : ℂ)) '' (Subtype.val ⁻¹' Card) :=
          by rw [TuningData.main, image_image]
      rw [h2, hemb.closure_image_eq, e0] at hroot
      obtain ⟨y, hy, hy'⟩ := hroot
      rwa [hemb.injective hy'] at hy
    have h3 : ∃ᶠ y in 𝓝 (T.τ i t₀), ∃ j < n, u j y ∈ 𝒦 w y := by
      rw [e0] at hatt
      have h4 : ∀ᶠ y : M in 𝓝 (T.τ i t₀), (y : ℂ) ≠ 1 / 4 :=
          continuous_subtypeVal.continuousAt.eventually_ne (T.quarter_notMem i t₀)
      refine ((mem_closure_iff_frequently.1 h1).and_eventually ((hcw.continuousAt.eventually
          hatt).and h4)).mono ?_
      rintro y ⟨a1, a2, a3⟩
      obtain ⟨b1, b2⟩ := a2 ⟨_, ⟨y, a1, rfl⟩, rfl⟩
      have ho : Prim.OffRoot T w y := .inr (.inl a3)
      obtain ⟨j, hj⟩ := Vertex.attracts b1.fix b2
      have b3 : ∀ q, (f (T.comp w y : M))^[n * q] 0 ∈ 𝒦 w y := fun q => by
        induction q with
        | zero => simpa using S.zero_mem w y ho
        | succ q ih =>
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
          have := S.cyc w y ho
          rw [← this]; exact ⟨_, ih, rfl⟩
      have b4 : (f (T.comp w y : M))^[j * (n - 1)] (x (T.comp w y : M)) ∈ 𝒦 w y := by
        have t1 := ((f_iter_diff (T.comp w y : M) (j * (n - 1))).continuous.tendsto _).comp hj
        refine (S.compact w y ho).isClosed.mem_of_tendsto t1 (Eventually.of_forall fun k => ?_)
        have e : j * (n - 1) + (n * k + j) = n * (k + j) := by
          obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          rw [hn', Nat.add_sub_cancel]; ring
        rw [Function.comp_apply, ← Function.iterate_add_apply, e]
        exact b3 _
      refine ⟨j * (n - 1) % n, Nat.mod_lt _ hn, ?_⟩
      have e : (f (T.comp w y : M))^[j * (n - 1)] (x (T.comp w y : M)) = u (j * (n - 1) % n) y := by
        conv_lhs => rw [← Nat.mod_add_div (j * (n - 1)) n, Function.iterate_add_apply,
            Function.iterate_mul, Function.iterate_fixed b1.fix]
      rwa [← e]
    obtain ⟨j, hj, h4⟩ := exists_frequently h3
    exact ⟨j, hj, mem_of_tendsto hD hw (offRoot_snoc w i t₀) tendsto_id (huc j t₀) h4⟩
  have huniv : P = univ := IsClopen.eq_univ ⟨hPc, hPo⟩ ⟨_, hPr⟩
  obtain ⟨j, hj, h⟩ : t ∈ P := huniv ▸ mem_univ t
  exact ⟨j, hj, by rw [hcop]; exact h⟩

/-- two analytic functions that agree near the root of a copy on the component to which it is
attached agree on the copy -/
theorem mult_eq (hM : IsPreconnected M) {v : List T.P} {U U' A : Set ℂ} {g h : ℂ → ℂ}
    (hU : IsOpen U) (hU' : IsOpen U') (hs : Subtype.val '' T.copy v ⊆ U) (hs' : Subtype.val ''
    T.copy v ⊆ U')
    (hg : DifferentiableOn ℂ g U) (hh : DifferentiableOn ℂ h U') (hA : T.root v ∈ closure A)
        (hA' : T.root v ∉ A) (he : ∀ᶠ c in 𝓝 (T.root v), c ∈ A → g c = h c) :
    ∀ c ∈ Subtype.val '' T.copy v, g c = h c := by
  have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.1 hM
  have hcw : Continuous fun y : M => ((T.comp v y : M) : ℂ) := continuous_subtypeVal.comp
      (T.continuous_comp v)
  have hm : ∀ t : M, ((T.comp v t : M) : ℂ) ∈ Subtype.val '' T.copy v := fun t => ⟨_, ⟨t, rfl⟩, rfl⟩
  have ag : ∀ t : M, AnalyticAt ℂ g (T.comp v t : M) := fun t => hg.analyticAt (hU.mem_nhds (hs
      (hm t)))
  have ah : ∀ t : M, AnalyticAt ℂ h (T.comp v t : M) := fun t => hh.analyticAt (hU'.mem_nhds (hs'
      (hm t)))
  set P : Set M := {t | ∀ᶠ c in 𝓝 ((T.comp v t : M) : ℂ), g c = h c} with hP
  have hPo : IsOpen P := isOpen_iff_mem_nhds.2 fun t₀ h0 => hcw.continuousAt.eventually
      h0.eventually_nhds
  have hPc : IsClosed P := isClosed_iff_frequently.2 fun t₀ h0 => by
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((ag t₀).eventually_analyticAt.and (ah
        t₀).eventually_analyticAt)
    obtain ⟨t, h1, h2⟩ := (h0.and_eventually (hcw.continuousAt.eventually (ball_mem_nhds _
        hr))).exists
    have h3 : EqOn g h (ball ((T.comp v t₀ : M) : ℂ) r) :=
        AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun c hc => (hb c hc).1)
        (fun c hc => (hb c hc).2)
      (convex_ball _ _).isPreconnected h2 h1
    exact h3.eventuallyEq_of_mem (ball_mem_nhds _ hr)
  have hPr : (⟨1 / 4, quarter_mem_M⟩ : M) ∈ P := by
    refine ((ag _).frequently_eq_iff_eventually_eq (ah _)).1 ?_
    change ∃ᶠ c in 𝓝[≠] (T.root v), g c = h c
    have h1 : ∃ᶠ c in 𝓝[≠] (T.root v), c ∈ A := by
      rw [frequently_nhdsWithin_iff]
      exact (mem_closure_iff_frequently.1 hA).mono fun c hc => ⟨hc, fun h => hA' (by rwa
          [mem_singleton_iff.1 h] at hc)⟩
    exact (h1.and_eventually (he.filter_mono nhdsWithin_le_nhds)).mono fun c hc => hc.2 hc.1
  have huniv : P = univ := IsClopen.eq_univ ⟨hPc, hPo⟩ ⟨_, hPr⟩
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  have : t ∈ P := huniv ▸ mem_univ t
  exact this.self_of_nhds

end MLC.Annul

namespace MLC.Annul
open MLC.Bound MLC.Harnack MLC.Pseudo MLC.ArmLoop MLC.SatFam
open MLC.ArcOrder (Boettcher VertexRays)

variable {T : TuningData} {𝒦 : List T.P → M → Set ℂ} {rot : T.P → ℝ} {Φ : ℂ → ℂ → ℂ}

lemma coprime_of_prim {p : ℕ} (hp : 0 < p) {t : ℝ} {a : ℤ} (ht : t = a / p) (h : IsPrimitiveRoot
    (Chart.e t) p) : IsCoprime a (p : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  set d := Int.gcd a p with hd
  have hd0 : 0 < d := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hp.ne')
  obtain ⟨a', ha'⟩ : (d : ℤ) ∣ a := Int.gcd_dvd_left _ _
  obtain ⟨p', hp'⟩ : d ∣ p := by exact_mod_cast (Int.gcd_dvd_right a (p : ℤ))
  have hp'0 : 0 < p' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hp'; omega
  have h1 : Chart.e t ^ p' = 1 := by
    rw [Chart.e, ← exp_natCast_mul, Complex.exp_eq_one_iff]
    refine ⟨a', ?_⟩
    have e1 : (a : ℂ) = d * a' := by exact_mod_cast ha'
    have e2 : (p : ℂ) = d * p' := by exact_mod_cast hp'
    have h2 : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    have h3 : (p' : ℂ) ≠ 0 := by exact_mod_cast hp'0.ne'
    rw [ht]; push_cast; rw [e1, e2]; field_simp
  have h2 := Nat.le_of_dvd hp'0 (h.dvd_of_pow_eq_one _ h1)
  rw [hp'] at h2
  nlinarith

lemma crits_eq (c : ℂ) (n : ℕ) : (fun j => (f c)^[j] 0) '' Icc 2 n = crits c n := by
  ext z; constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj.1, hj.2, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨j, ⟨h1, h2⟩, rfl⟩

/-- **The continued cycle at a parameter of the copy off its root**: a point in the small filled
Julia set of `w`, with the multiplier `μ w i c`, repelling, and with its rays. -/
theorem exists_point [T.Quarter] (hM : IsPreconnected M) (S : Prim.SmallJuliaSets T 𝒦)
    (hD : DiskChoice T 𝒦) (hC : WakeCycle T rot Φ) {μ : List T.P → T.P → ℂ → ℂ} {U : List T.P →
    T.P → Set ℂ}
    (hμ : CopyMult T rot μ U) {w : List T.P} {i : T.P} (hw : ∀ j ∈ w, T.satellite j)
        (hi : T.satellite i) {t : M} {c : ℂ} (hc : ((T.comp (w ++ [i]) t : M) : ℂ) = c)
    (hr : c ≠ T.root (w ++ [i])) : ∃ z ∈ 𝒦 w (T.τ i t), (f c)^[T.wordPeriod w] z =
        z ∧ deriv (f c)^[T.wordPeriod w] z = μ w i c ∧ 1 < ‖μ w i c‖ ∧
      ∀ a : ℤ, rot i = a / T.period i → ∃ th, VertexRays (T.period i) (T.wordPeriod w) a (f c z)
          (Φ c) th := by
  obtain ⟨x, V, h1, h2, h3, h4, h5, h6, h7⟩ := hC w i hw hi
  have hcm : c ∈ Subtype.val '' T.copy (w ++ [i]) := ⟨_, ⟨t, rfl⟩, hc⟩
  obtain ⟨b1, b2⟩ := h7 c hcm hr
  obtain ⟨j, -, hj⟩ := cycle_meets hM S hD hw h1 h2 h3 h4 h5 h6 t
  rw [hc] at hj
  have hfix := h4 c (h2 hcm)
  -- the multiplier
  have hg : DifferentiableOn ℂ (fun c => deriv (f c)^[T.wordPeriod w] (x c)) V := fun c hc =>
    ((Vertex.analyticAt_mult (n := T.wordPeriod w) h1 (ψ := fun c => c) differentiableOn_id h3)
        c hc).differentiableAt.differentiableWithinAt
  have hroot : T.root (w ++ [i]) ∉ T.main w := fun h => by
    have := ((hμ.att w i hw hi).self_of_nhds h).1
    rw [hμ.root w i hw hi, Chart.norm_e] at this
    exact lt_irrefl _ this
  have hm : deriv (f c)^[T.wordPeriod w] (x c) = μ w i c := by
    refine mult_eq hM h1 (hμ.isOpen w i hw hi) h2 (hμ.sub w i hw hi) hg (hμ.diff w i hw hi)
        h5 hroot ?_ c hcm
    filter_upwards [h6, hμ.att w i hw hi] with c a1 a2 hcA
    obtain ⟨d1, d2⟩ := a1 hcA
    obtain ⟨d3, z, d4⟩ := a2 hcA
    exact (SatRoot.attracting_cyc d1 d4 d2 d3).2
  refine ⟨(f c)^[j] (x c), hj, ?_, ?_, hm ▸ b1, fun a ha => ?_⟩
  · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix]
  · rw [← hm]; exact MLC.AMap.m_iter hfix j
  · obtain ⟨th, h⟩ := b2 a ha (j + 1)
    rw [Function.iterate_succ_apply'] at h
    exact ⟨th, h⟩

/-- **[Jas26b, Proposition 3.1] for the components of satellite words**, with the loop length
`ell` of Definition 3.2. All hypotheses are ACCEPTED:
* `hU` (uniformization), `hS` (Schoenflies, for the free homotopy of two Jordan curves), `hJI`
  (Jordan curve theorem with winding numbers), `hR` (Riemann map of the complement of a full
  continuum);
* `hM`: `M` is connected (Douady-Hubbard);
* `S`: the small filled Julia sets, `hD`: their disks and the continuous choice of these;
* `hΦ`: the Böttcher coordinate at `∞`; `hC`: the continued cycle and its rays;
* `L`: `rot i` has denominator `T.period i`. `hμ` is proved in `MLC/CopyMult.lean`. -/
theorem smallReturns [T.Quarter] (hU : MLC.FinOrb.CuspUniformization) (hS : Schoenflies)
    (hJI : JordanIndex) (hR : ExtRiemann) (hM : IsPreconnected M) (S : Prim.SmallJuliaSets T 𝒦)
    (hD : DiskChoice T 𝒦)
    (hΦ : ∀ c ∈ M, Boettcher c (Φ c)) (hC : WakeCycle T rot Φ) (L : SatLink T rot)
        {μ : List T.P → T.P → ℂ → ℂ} {U : List T.P → T.P → Set ℂ} (hμ : CopyMult T rot μ U) :
    SmallReturns T rot 𝒦 μ where
  self := by
    rintro w i hw hi a ha _ ⟨_, ⟨t, rfl⟩, rfl⟩ hr
    have hp : 0 < T.period i := by have := T.two_le_period i; omega
    obtain ⟨z, h1, h2, h3, h4, h5⟩ := exists_point hM S hD hC hμ hw hi rfl hr
    obtain ⟨th, h6⟩ := h5 a ha
    have ho := offRoot_snoc w i t
    obtain ⟨D', D, h7, -, -⟩ := hD w hw _ ho
    have H := h7.self_of_nhds
    have hcop : T.comp (w ++ [i]) t = T.comp w (T.τ i t) := Prim.comp_snoc w i t
    have hb := hΦ _ (T.comp (w ++ [i]) t).property
    rw [hcop] at h2 h3 h4 h6 hb ⊢
    rw [ell_eq, crits_eq]
    exact smallJulia_of hU hS hJI hR H (wordPeriod_pos w) one_pos (S.zero_mem _ _ ho)
        (S.meet _ _ ho) hb h1 (by rw [mul_one]; exact h2) (by rw [mul_one]; exact h3) h4 hp
      (coprime_of_prim hp ha (L.prim i hi)) (by rw [mul_one]; exact h6)
  parent := by
    rintro v j i hv hj hi a ha _ ⟨_, ⟨t, rfl⟩, rfl⟩ hr
    have hp : 0 < T.period i := by have := T.two_le_period i; omega
    have hk : 0 < T.period j := by have := T.two_le_period j; omega
    have hw : ∀ h ∈ v ++ [j], T.satellite h := fun h hh => by
      rcases List.mem_append.1 hh with h' | h'
      · exact hv h h'
      · rw [List.mem_singleton.1 h']; exact hj
    obtain ⟨z, h1, h2, h3, h4, h5⟩ := exists_point hM S hD hC hμ hw hi rfl hr
    obtain ⟨th, h6⟩ := h5 a ha
    have h1' := S.nested v j _ (offRoot_snoc (v ++ [j]) i t) h1
    have ho := offRoot_snoc v j (T.τ i t)
    obtain ⟨D', D, h7, -, -⟩ := hD v hv _ ho
    have H := h7.self_of_nhds
    have hcop : T.comp (v ++ [j] ++ [i]) t = T.comp v (T.τ j (T.τ i t)) := by rw [Prim.comp_snoc,
        Prim.comp_snoc]
    have hb := hΦ _ (T.comp (v ++ [j] ++ [i]) t).property
    rw [Prim.wordPeriod_snoc] at h2 h3 h6
    rw [hcop] at h2 h3 h4 h6 hb ⊢
    rw [ell_eq, crits_eq]
    exact smallJulia_of hU hS hJI hR H (wordPeriod_pos v) hk (S.zero_mem _ _ ho) (S.meet _ _ ho)
        hb h1' h2 h3 h4 hp (coprime_of_prim hp ha (L.prim i hi)) h6

end MLC.Annul
