/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignActualZ
public import LeanPool.MandelbrotLocalConnectivity.Primitive

/-!
# The closed immediate basins at the center of a primitive copy are disjoint

[Jas26a, Lemma 5.1] at `c = a`, for the closed basins: they lie in the small filled Julia sets,
which are disjoint by `Prim.lemma_5_1`. Then all fields of
`Pseudo.Basin` hold, and with `MFacts.modelFacts'` the structure `Primitive.CenterFacts` needs
only its field `star`.
-/

public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.BasinDisj
open MLC.Height (basin)

/--
`0` is an attracting point of `g`, and `E` a neighborhood of `0`; `K` is the set of points that
stay in `E`. A connected set `B` that `F` maps into the basin of `0` (`F` a continuous map)
and one of whose points is mapped into `K` is mapped into `K`: in `B` the preimage of `K` is open
and closed.
-/
theorem maps_K {g F : ℂ → ℂ} {E B : Set ℂ} {z₀ : ℂ} (hg : Continuous g) (hF : Continuous F)
    (hE : IsOpen E) (hK : IsClosed (HC.Kf g E)) (h0 : HC.Kf g E ∈ 𝓝 (0 : ℂ))
    (hB : IsPreconnected B) (hz : z₀ ∈ B) (hz' : F z₀ ∈ HC.Kf g E)
    (hat : ∀ z ∈ B, Tendsto (fun n => g^[n] (F z)) atTop (𝓝 0)) :
    MapsTo F (closure B) (HC.Kf g E) :=
  by
  have hop : ∀ z ∈ B, F z ∈ HC.Kf g E → z ∈ interior (F ⁻¹' HC.Kf g E) :=
    by
    intro z hzB hzK
    obtain ⟨n, hn⟩ := ((hat z hzB).eventually (interior_mem_nhds.2 h0)).exists
    have h1 : ∀ᶠ v in 𝓝 z, g^[n] (F v) ∈ HC.Kf g E :=
      ((hg.iterate n).comp hF).continuousAt.eventually_mem (mem_interior_iff_mem_nhds.1 hn)
    have h2 : ∀ᶠ v in 𝓝 z, ∀ k ∈ Finset.range n, g^[k] (F v) ∈ E :=
      by
      rw [Filter.eventually_all_finset]
      exact fun k _ =>
        ((hg.iterate k).comp hF).continuousAt.eventually_mem (hE.mem_nhds (hzK k))
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [h1, h2] with v hv1 hv2 k
    rcases lt_or_ge k n with h | h
    · exact hv2 k (Finset.mem_range.2 h)
    · have := hv1 (k - n)
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel h] at this
  have key : B ⊆ interior (F ⁻¹' HC.Kf g E) :=
    hB.subset_of_closure_inter_subset isOpen_interior ⟨z₀, hz, hop z₀ hz hz'⟩ fun z hz =>
      hop z hz.2 ((hK.preimage hF).closure_subset_iff.2 interior_subset hz.1)
  exact fun z hz => (hK.preimage hF).closure_subset_iff.2 (key.trans interior_subset) hz

/-- a superattracting fixed point `0` has a neighborhood of points that stay in `E` -/
lemma Kf_nhds {g : ℂ → ℂ} {E : Set ℂ} (hE : E ∈ 𝓝 (0 : ℂ)) (h0 : g 0 = 0)
    (hd : HasDerivAt g 0 0) : HC.Kf g E ∈ 𝓝 (0 : ℂ) :=
  by
  obtain ⟨r, hr, h1⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hd.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨s, hs, h2⟩ := Metric.mem_nhds_iff.1 hE
  refine mem_of_superset (ball_mem_nhds 0 (lt_min hr hs)) fun w hw n => ?_
  have h3 : ∀ n, g^[n] w ∈ ball (0 : ℂ) (min r s) :=
    by
    intro n
    induction n with
    | zero => exact hw
    | succ n ih =>
      have h4 := h1 _ (ball_subset_ball (min_le_left _ _) ih)
      rw [Function.iterate_succ_apply', mem_ball_zero_iff]
      rw [mem_ball_zero_iff] at ih
      simp only [h0, sub_zero, smul_zero] at h4
      linarith [norm_nonneg (g^[n] w)]
  exact h2 (ball_subset_ball (min_le_right _ _) (h3 n))

variable {T : TuningData} {𝒦 : List T.P → M → Set ℂ} {w : List T.P} {i : T.P}

/-- **[Jas26a, Lemma 5.1] at the center**, for the closed immediate basins. -/
theorem model [T.Quarter] (F : SizeFacts T) (S : Prim.SmallJuliaSets T 𝒦) (hT :
    Primitive.TuningClass T 𝒦) (hi : ¬ T.satellite i) : Height.Model (HC.cen T w i) (HC.per T w i)
    := by
  set a := HC.cen T w i with ha
  set p := HC.per T w i with hp
  have hper : (f a)^[p] 0 = 0 := F.center_per (w ++ [i])
  refine ⟨hper, ?_⟩
  obtain ⟨E, V, hQL, -, hKE⟩ := hT w i hi ⟨0, zero_mem_M⟩
  have e : HC.pt T w i ⟨0, zero_mem_M⟩ = a := rfl
  rw [e] at hQL hKE
  have hoff : Prim.OffRoot T (w ++ [i]) ⟨0, zero_mem_M⟩ := Or.inr (Or.inr ⟨w, i, rfl, hi⟩)
  have hKc : IsClosed (HC.Kf (f a)^[p] E) := by rw [hKE]; exact (S.compact _ _ hoff).isClosed
  have h0K : (0 : ℂ) ∈ HC.Kf (f a)^[p] E := by rw [hKE]; exact S.zero_mem _ _ hoff
  have hE : IsOpen E := hQL.isOpen
  have hc : Continuous (f a) := Prim.f_cont a
  have hg : Continuous (f a)^[p] := hc.iterate p
  have hd : ∀ hp0 : 0 < p, HasDerivAt (f a)^[p] 0 0 := fun hp0 => by
    have h1 := hasDerivAt_iterate p a 0
    rwa [show mult p a 0 = 0 from Finset.prod_eq_zero (Finset.mem_range.2 hp0) (by simp)] at h1
  -- `f^m` maps the basin of `f^j(0)` into `K`, when `m + j = p`
  have sub : ∀ j < p, MapsTo (f a)^[p - j] (basin a p j) (HC.Kf (f a)^[p] E) := by
    intro j hj
    have hz : (f a)^[p - j] ((f a)^[j] 0) = 0 := by rw [← Function.iterate_add_apply,
        Nat.sub_add_cancel hj.le, hper]
    have hz0 : (f a)^[j] 0 ∈ {z | Tendsto (fun n => (f a)^[p * n] z) atTop (𝓝 ((f a)^[j] 0))} := by
      refine tendsto_const_nhds.congr fun n => ?_
      have h2 : ∀ n, ((f a)^[p])^[n] 0 = 0 := fun n => Function.iterate_fixed hper n
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
          Function.iterate_mul, h2]
    refine maps_K hg (hc.iterate _) hE hKc (Kf_nhds (hE.mem_nhds (h0K 0)) hper (hd (by omega)))
        isPreconnected_connectedComponentIn (mem_connectedComponentIn hz0) (by rwa [hz])
        fun z hz' => ?_
    have h3 : Tendsto (fun n => (f a)^[p * n] z) atTop (𝓝 ((f a)^[j] 0)) :=
        connectedComponentIn_subset _ _ hz'
    have h4 := ((hc.iterate (p - j)).tendsto _).comp h3
    rw [hz] at h4
    refine h4.congr fun n => ?_
    rw [Function.comp_apply, ← Function.iterate_mul, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, add_comm]
  have main : ∀ j < p, ∀ k < p, j < k → Disjoint (basin a p j) (basin a p k) := by
    intro j hj k hk hjk
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 := sub j hj hx
    have h2 := sub k hk hx'
    have h3 : (f a)^[p - j] x = (f a)^[k - j] ((f a)^[p - k] x) :=
        by rw [← Function.iterate_add_apply]; congr 2; omega
    have h5 := Prim.lemma_5_1 S (w := w) hi ⟨0, zero_mem_M⟩ 0 (by change 0 < p; omega) (k - j)
        (by change k - j < p; omega) (by omega)
    rw [← hKE] at h5
    exact Set.disjoint_left.1 h5 ⟨_, h1, rfl⟩ ⟨_, h2, h3.symm⟩
  intro j hj k hk hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact main j hj k hk h
  · exact (main k hk j hj h).symm

/--
The field `basin` of `Primitive.CenterFacts`, from the theorem of Douady and Hubbard on hyperbolic
quadratic polynomials and Lemma 5.1.
-/
theorem exists_basin {a : ℂ} {p : ℕ} (hS : Annul.Schoenflies) (hBJ : AlignM.BasinJordan)
    (hp : 0 < p) (Mo : Height.Model a p) : Pseudo.Basin a p (Height.basin a p) :=
  by
  have hz :
    ∀ j, (f a)^[j] 0 ∈ {z | Tendsto (fun n => (f a)^[p * n] z) atTop (𝓝 ((f a)^[j] 0))} :=
    by
    intro j
    refine tendsto_const_nhds.congr fun n => ?_
    have h2 : ∀ n, ((f a)^[p])^[n] 0 = 0 := fun n => Function.iterate_fixed Mo.per n
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
      Function.iterate_mul, h2]
  refine
    ⟨fun j hj => ?_, fun j hj => (hBJ a p hp Mo j hj).1, fun j _ => ?_, fun j hj => ?_,
      fun j _ => ?_, Mo.disj, ?_⟩
  · have := (AlignM.BB_open Mo.per hj).interior_eq
    simp only [Height.basin, mul_comm _ p]
    exact
      congrArg closure (congrArg (fun s => connectedComponentIn s ((f a)^[j] 0)) this.symm)
  · exact
      ⟨⟨_, subset_closure (mem_connectedComponentIn (hz j))⟩,
        isPreconnected_connectedComponentIn.closure⟩
  · obtain ⟨g, hg⟩ := AlignM.jordan_chart hS (hBJ a p hp Mo j hj)
    rw [← hg, ← image_compl_eq g.bijective]
    exact (Sides.compl_closedBall 0 1).isPreconnected.image g g.continuous.continuousOn
  · exact subset_closure (mem_connectedComponentIn (hz j))
  · intro v hv
    rw [PlanarPairs.un_eq_cyc] at hv ⊢
    exact (PlanarPairs.basin_inv hp Mo).1 hv

/-- `Primitive.CenterFacts` without the fields `model` and `basin`, which are proved -/
theorem centerFacts [T.Quarter] {R : ℂ → ℝ → ℝ → ℂ} (hS : Annul.Schoenflies)
    (hBJ : AlignM.BasinJordan) (hPM : AlignActual.ModelFacts) (F : SizeFacts T)
    (S : Prim.SmallJuliaSets T 𝒦) (hT : Primitive.TuningClass T 𝒦)
    (hst : ∀ w i, ¬T.satellite i → Prim.StarFacts R (HC.cen T w i)) :
    Primitive.CenterFacts T R :=
  by
  have hp : ∀ w i, 2 ≤ HC.per T w i := fun w i =>
    by
    have h1 := T.one_le_wordPeriod w
    have h2 := T.two_le_period i
    have h3 : HC.per T w i = T.wordPeriod w * T.period i := by
      simp [HC.per, TuningData.wordPeriod]
    rw [h3]; nlinarith
  exact
    ⟨fun w i hi => hPM _ _ (model F S hT hi) (hp w i), hst, fun w i hi =>
      ⟨_, exists_basin hS hBJ (by have := hp w i; omega) (model F S hT hi)⟩⟩

end MLC.BasinDisj
