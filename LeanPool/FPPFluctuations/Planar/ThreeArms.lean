/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Planar.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Statements.Space.Pt
import LeanPool.FPPFluctuations.Planar.Approx.Grid
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The continuum three-arms obstruction

Choose compact cores in the three arms. Radial segments from their boundary
points give routes into smaller disks and out beyond a large square. Disjoint
compact sets have disjoint samples on a sufficiently fine lattice, where the
first hits of the two disks and the first exits from the square supply the
adjacencies in the lattice obstruction.
-/

@[expose] public section

namespace FPPFluctuations.Planar

open Set Filter Metric Function
open scoped Topology

private abbrev Plane := IsotropicVariance.Pt 1

private noncomputable def coordinates : Plane ≃L[ℝ] ℝ × ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 1))).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)))

private theorem compact_core {K : Set Plane} (hK : IsPathConnected K)
    {a b d : Plane} (ha : a ∈ K) (hb : b ∈ K) (hd : d ∈ K) :
    ∃ C ⊆ K, IsCompact C ∧ IsPreconnected C ∧ a ∈ C ∧ b ∈ C ∧ d ∈ C := by
  let f := hK.joinedIn a ha b hb
  let g := hK.joinedIn a ha d hd
  refine ⟨range f.somePath ∪ range g.somePath, ?_, ?_, ?_,
    Or.inl f.somePath.source_mem_range, Or.inl f.somePath.target_mem_range,
    Or.inr g.somePath.target_mem_range⟩
  · exact union_subset (range_subset_iff.mpr f.somePath_mem) (range_subset_iff.mpr g.somePath_mem)
  · exact (isCompact_range f.somePath.continuous).union (isCompact_range g.somePath.continuous)
  · exact (isConnected_range f.somePath.continuous).isPreconnected.union a
      f.somePath.source_mem_range g.somePath.source_mem_range
      (isConnected_range g.somePath.continuous).isPreconnected

private def radial (c a : Plane) (t : ℝ) : Plane :=
  c + t • (a - c)

private theorem radial_one (c a : Plane) : radial c a 1 = a := by
  simp [radial, add_sub_cancel]

private theorem radial_continuous (c a : Plane) : Continuous (radial c a) :=
  continuous_const.add (continuous_id.smul continuous_const)

private theorem radial_dist {c a : Plane} {r t : ℝ} (ha : a ∈ sphere c r) (ht : 0 ≤ t) :
    dist (radial c a t) c = t * r := by
  rw [dist_eq_norm, radial, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
    ← dist_eq_norm, mem_sphere.mp ha]

private theorem radial_injective {c a b : Plane} {r t u : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere c r) (hb : b ∈ sphere c r)
    (ht : 0 < t) (hu : 0 < u) (h : radial c a t = radial c b u) : a = b := by
  have he : t * r = u * r := by
    rw [← radial_dist ha ht.le, ← radial_dist hb hu.le, h]
  have htu : t = u := (mul_left_inj' hr.ne').mp he
  subst u
  have hs : t • (a - c) = t • (b - c) := add_left_cancel h
  have hh := congrArg (fun x : Plane => t⁻¹ • x) hs
  simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_left_inj] using hh

private theorem radial_inner_subset {c a : Plane} {r : ℝ}
    (hr : 0 < r) (ha : a ∈ sphere c r) :
    radial c a '' Icc (1 / 2) 1 ⊆ closedBall c r := by
  rintro _ ⟨t, ht, rfl⟩
  exact mem_closedBall.mpr ((radial_dist ha (by linarith [ht.1])).trans_le
    (mul_le_of_le_one_left hr.le ht.2))

private theorem radial_inner_attach {c a : Plane} {r : ℝ}
    (hr : 0 < r) (ha : a ∈ sphere c r) :
    radial c a '' Icc (1 / 2) 1 ⊆ {a} ∪ ball c r := by
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.2.lt_or_eq with hlt | rfl
  · right
    exact mem_ball.mpr ((radial_dist ha (by linarith [ht.1])).trans_lt
      (mul_lt_of_lt_one_left hr hlt))
  · left
    exact radial_one c a

private theorem radial_outer_attach {c a : Plane} {R L : ℝ}
    (hR : 0 < R) (ha : a ∈ sphere c R) :
    radial c a '' Icc 1 L ⊆ {a} ∪ (closedBall c R)ᶜ := by
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.lt_or_eq with hlt | he
  · right
    exact fun h => (not_lt_of_ge (mem_closedBall.mp h))
      ((lt_mul_of_one_lt_left hR hlt).trans_eq (radial_dist ha (by positivity)).symm)
  · subst t
    left
    exact radial_one c a

private theorem radial_pairwise {c : Plane} {r : ℝ} (hr : 0 < r)
    {a : Fin 3 → Plane} (ha : ∀ i, a i ∈ sphere c r) (hinj : Injective a)
    {I : Fin 3 → Set ℝ} (hI : ∀ i, I i ⊆ Ioi 0) :
    Pairwise fun i j => Disjoint (radial c (a i) '' I i) (radial c (a j) '' I j) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  rintro x ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
  exact hij (hinj (radial_injective hr (ha i) (ha j) (hI i ht) (hI j hu) he.symm))

private theorem attach_pairwise {A S : Fin 3 → Set Plane} {D : Set Plane}
    (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (hAD : ∀ i, Disjoint (A i) D) (hSD : ∀ i, S i ⊆ A i ∪ D) :
    Pairwise fun i j => Disjoint (A i ∪ S i) (A j ∪ S j) := by
  intro i j hij
  refine disjoint_left.mpr fun x hx hy => ?_
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (disjoint_left.mp (hA hij)) hx hy
  · exact (hSD j hy).elim (disjoint_left.mp (hA hij) hx) (disjoint_left.mp (hAD i) hx)
  · exact (hSD i hx).elim (fun h => disjoint_left.mp (hA hij) h hy) (disjoint_left.mp (hAD j) hy)
  · exact (disjoint_left.mp (hS hij)) hx hy

private theorem radial_far {c a : Plane} (hac : a ≠ c) {M : ℝ} (hM : 0 ≤ M) :
    ∃ L : ℝ, 1 ≤ L ∧ M + 3 ≤ ‖coordinates (radial c a L)‖ := by
  let w := coordinates (a - c)
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr fun h =>
    hac (sub_eq_zero.mp (coordinates.injective (h.trans coordinates.map_zero.symm)))
  let L := 1 + (M + 3 + ‖coordinates c‖) / ‖w‖
  have hL : 1 ≤ L := le_add_of_nonneg_right (div_nonneg (by positivity) hw.le)
  refine ⟨L, hL, ?_⟩
  have hLt : 0 ≤ L := zero_le_one.trans hL
  have hnorm := norm_le_insert' (L • w) (coordinates (radial c a L))
  rw [radial, map_add, map_smul] at hnorm
  change ‖L • w‖ ≤ ‖coordinates c + L • w‖ + ‖L • w - (coordinates c + L • w)‖ at hnorm
  have hsub : L • w - (coordinates c + L • w) = -coordinates c := by abel
  rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hLt] at hnorm
  have hm : L * ‖w‖ = ‖w‖ + (M + 3 + ‖coordinates c‖) := by
    rw [show L = 1 + (M + 3 + ‖coordinates c‖) / ‖w‖ from rfl, add_mul, one_mul,
      div_mul_cancel₀ _ hw.ne']
  change M + 3 ≤ ‖coordinates (c + L • (a - c))‖
  rw [map_add, map_smul]
  change M + 3 ≤ ‖coordinates c + L • w‖
  linarith only [hnorm, hm, hw]

/-- Three disjoint path-connected arms cannot all reach two disjoint interior disks
and the outer circle while avoiding the interiors of the disks. -/
theorem not_three_arms_of_lattice (hlat : LatticeNoThreeArms)
    {c p q : IsotropicVariance.Pt 1} {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hpq : Disjoint (Metric.closedBall p r₁) (Metric.closedBall q r₂))
    (hp : Metric.closedBall p r₁ ⊆ Metric.ball c R) (hq : Metric.closedBall q r₂ ⊆ Metric.ball c R)
    {K : Fin 3 → Set (IsotropicVariance.Pt 1)} (hK : ∀ i, IsPathConnected (K i))
    (hKK : Pairwise fun i j => Disjoint (K i) (K j)) (hKR : ∀ i, K i ⊆ Metric.closedBall c R)
    (hKpq : ∀ i, Disjoint (K i) (Metric.ball p r₁ ∪ Metric.ball q r₂))
    (hKp : ∀ i, (K i ∩ Metric.closedBall p r₁).Nonempty)
    (hKq : ∀ i, (K i ∩ Metric.closedBall q r₂).Nonempty)
    (hKc : ∀ i, (K i ∩ Metric.sphere c R).Nonempty) : False := by
  classical
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.mp (hp (mem_closedBall_self hr₁.le)))
  choose a ha using hKc
  choose b hb using hKp
  choose d hd using hKq
  have hbs (i : Fin 3) : b i ∈ sphere p r₁ :=
    mem_sphere.mpr (le_antisymm (mem_closedBall.mp (hb i).2)
      (le_of_not_gt fun h => disjoint_left.mp (hKpq i) (hb i).1 (Or.inl (mem_ball.mpr h))))
  have hds (i : Fin 3) : d i ∈ sphere q r₂ :=
    mem_sphere.mpr (le_antisymm (mem_closedBall.mp (hd i).2)
      (le_of_not_gt fun h => disjoint_left.mp (hKpq i) (hd i).1 (Or.inr (mem_ball.mpr h))))
  choose C hCK hCc hCp hCa hCb hCd using
    fun i => compact_core (hK i) (ha i).1 (hb i).1 (hd i).1
  have inj {x : Fin 3 → Plane} (hx : ∀ i, x i ∈ K i) : Injective x := by
    intro i j hij
    by_contra hne
    exact disjoint_left.mp (hKK hne) (hx i) (hij.symm ▸ hx j)
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp
    (((isCompact_closedBall c R).image coordinates.continuous).isBounded)
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound {x : Plane} (hx : x ∈ closedBall c R) : ‖coordinates x‖ ≤ M :=
    (by simpa only [mem_closedBall, dist_zero_right] using hM₀ (mem_image_of_mem coordinates hx) :
      ‖coordinates x‖ ≤ M₀).trans (le_max_left _ _)
  choose L hL hfar using fun i => radial_far (ne_of_mem_sphere (ha i).2 hR.ne') hM
  let U i := radial p (b i) '' Icc (1 / 2) 1
  let V i := radial q (d i) '' Icc (1 / 2) 1
  let O i := radial c (a i) '' Icc 1 (L i)
  let P i := C i ∪ U i
  let Q i := C i ∪ V i
  let A i := (P i ∪ V i) ∪ O i
  let D₁ := closedBall p (r₁ / 2)
  let D₂ := closedBall q (r₂ / 2)
  have hD₁ : D₁ ⊆ ball p r₁ := fun _ hx =>
    mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith only [hr₁]))
  have hD₂ : D₂ ⊆ ball q r₂ := fun _ hx =>
    mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith only [hr₂]))
  have hU₀ i : U i ⊆ closedBall p r₁ := radial_inner_subset hr₁ (hbs i)
  have hV₀ i : V i ⊆ closedBall q r₂ := radial_inner_subset hr₂ (hds i)
  have hC₀ i : C i ⊆ closedBall c R := (hCK i).trans (hKR i)
  have hP₀ i : P i ⊆ closedBall c R :=
    union_subset (hC₀ i) ((hU₀ i).trans (hp.trans ball_subset_closedBall))
  have hQ₀ i : Q i ⊆ closedBall c R :=
    union_subset (hC₀ i) ((hV₀ i).trans (hq.trans ball_subset_closedBall))
  have hC₁ i : Disjoint (C i) (ball p r₁) :=
    (hKpq i).mono (hCK i) subset_union_left
  have hC₂ i : Disjoint (C i) (ball q r₂) :=
    (hKpq i).mono (hCK i) subset_union_right
  have hP₂ i : Disjoint (P i) (ball q r₂) :=
    disjoint_union_left.mpr ⟨hC₂ i, hpq.mono (hU₀ i) ball_subset_closedBall⟩
  have hQ₁ i : Disjoint (Q i) (ball p r₁) :=
    disjoint_union_left.mpr ⟨hC₁ i, hpq.symm.mono (hV₀ i) ball_subset_closedBall⟩
  have hO₀ i : Disjoint (O i) (ball c R) := by
    refine disjoint_left.mpr fun x hxO hx => ?_
    obtain ⟨t, ht, htx⟩ := hxO
    rw [← htx] at hx
    have ht₀ : 0 ≤ t := zero_le_one.trans ht.1
    have hg : R ≤ t * R := le_mul_of_one_le_left hR.le ht.1
    exact (not_lt_of_ge (hg.trans_eq (radial_dist (ha i).2 ht₀).symm)) (mem_ball.mp hx)
  have hAA : Pairwise fun i j => Disjoint (A i) (A j) := by
    have hCC : Pairwise fun i j => Disjoint (C i) (C j) :=
      fun i j hij => (hKK hij).mono (hCK i) (hCK j)
    have hUU : Pairwise fun i j => Disjoint (U i) (U j) :=
      radial_pairwise hr₁ hbs (inj fun i => (hb i).1) (fun _ _ ht => by
        exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1)
    have hVV : Pairwise fun i j => Disjoint (V i) (V j) :=
      radial_pairwise hr₂ hds (inj fun i => (hd i).1) (fun _ _ ht => by
        exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1)
    have hOO : Pairwise fun i j => Disjoint (O i) (O j) :=
      radial_pairwise hR (fun i => (ha i).2) (inj fun i => (ha i).1)
        (fun _ _ ht => zero_lt_one.trans_le ht.1)
    have hPP := attach_pairwise hCC hUU hC₁ (fun i =>
      (radial_inner_attach hr₁ (hbs i)).trans (union_subset_union
        (singleton_subset_iff.mpr (hCb i)) Subset.rfl))
    have hPV := attach_pairwise hPP hVV hP₂ (fun i =>
      (radial_inner_attach hr₂ (hds i)).trans (union_subset_union
        (singleton_subset_iff.mpr (Or.inl (hCd i))) Subset.rfl))
    refine attach_pairwise hPV hOO (D := (closedBall c R)ᶜ) ?_ ?_
    · intro i
      exact disjoint_left.mpr fun _ hx hy =>
        hy (hx.elim (fun h => hP₀ i h) (fun h => ball_subset_closedBall (hq (hV₀ i h))))
    · intro i
      exact (radial_outer_attach hR (ha i).2).trans (union_subset_union
        (singleton_subset_iff.mpr (Or.inl (Or.inl (hCa i)))) Subset.rfl)
  have hbU i : b i ∈ U i := ⟨1, ⟨by norm_num, le_rfl⟩, radial_one _ _⟩
  have hdV i : d i ∈ V i := ⟨1, ⟨by norm_num, le_rfl⟩, radial_one _ _⟩
  have haO i : a i ∈ O i := ⟨1, ⟨le_rfl, hL i⟩, radial_one _ _⟩
  have hPc i : IsPreconnected (P i) :=
    (hCp i).union (b i) (hCb i) (hbU i) (isPreconnected_Icc.image _ (radial_continuous _
    _).continuousOn)
  have hQc i : IsPreconnected (Q i) :=
    (hCp i).union (d i) (hCd i) (hdV i) (isPreconnected_Icc.image _ (radial_continuous _
    _).continuousOn)
  have hOc i : IsPreconnected (O i) :=
    isPreconnected_Icc.image _ (radial_continuous _ _).continuousOn
  have hUc i : IsCompact (U i) := isCompact_Icc.image (radial_continuous _ _)
  have hVc i : IsCompact (V i) := isCompact_Icc.image (radial_continuous _ _)
  have hOcomp i : IsCompact (O i) := isCompact_Icc.image (radial_continuous _ _)
  have hPcomp i : IsCompact (P i) := (hCc i).union (hUc i)
  have hQcomp i : IsCompact (Q i) := (hCc i).union (hVc i)
  have hAcomp i : IsCompact (A i) := ((hPcomp i).union (hVc i)).union (hOcomp i)
  have hD₁c : IsCompact D₁ := isCompact_closedBall _ _
  have hD₂c : IsCompact D₂ := isCompact_closedBall _ _
  have hDD := hpq.mono (hD₁.trans ball_subset_closedBall) (hD₂.trans ball_subset_closedBall)
  have hD₁R := hD₁.trans (ball_subset_closedBall.trans (hp.trans ball_subset_closedBall))
  have hD₂R := hD₂.trans (ball_subset_closedBall.trans (hq.trans ball_subset_closedBall))
  let sample e (S : Set Plane) := approxSample e (coordinates '' S)
  have disjoint_sample {S T : Set Plane} (hs : IsCompact S) (ht : IsCompact T) (hst : Disjoint S T)
  :
      ∀ᶠ e in 𝓝[>] (0 : ℝ), Disjoint (sample e S) (sample e T) :=
    approxSample_eventually_disjoint (hs.image coordinates.continuous) (ht.image
    coordinates.continuous)
      (disjoint_image_of_injective coordinates.injective hst)
  have evA : ∀ᶠ e in 𝓝[>] (0 : ℝ), Pairwise fun i j => Disjoint (sample e (A i)) (sample e (A j)) :=
  by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · exact (disjoint_sample (hAcomp i) (hAcomp j) (hAA hij)).mono fun _ h _ => h
  have evP := eventually_all.mpr fun i => disjoint_sample (hPcomp i) hD₂c ((hP₂ i).mono_right hD₂)
  have evQ := eventually_all.mpr fun i => disjoint_sample (hQcomp i) hD₁c ((hQ₁ i).mono_right hD₁)
  have evO := eventually_all.mpr fun i => disjoint_sample (hOcomp i) (hD₁c.union hD₂c)
    ((hO₀ i).mono_right (union_subset (hD₁.trans (ball_subset_closedBall.trans hp))
      (hD₂.trans (ball_subset_closedBall.trans hq))))
  have evSmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e < 1 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) <
    1)).filter_mono
      nhdsWithin_le_nhds] with e hpos hsmall
    exact ⟨hpos, hsmall⟩
  have ev : ∀ᶠ e in 𝓝[>] (0 : ℝ), (0 < e ∧ e < 1) ∧
      Disjoint (sample e D₁) (sample e D₂) ∧
      (Pairwise fun i j => Disjoint (sample e (A i)) (sample e (A j))) ∧
      (∀ i, Disjoint (sample e (P i)) (sample e D₂)) ∧
      (∀ i, Disjoint (sample e (Q i)) (sample e D₁)) ∧
      (∀ i, Disjoint (sample e (O i)) (sample e (D₁ ∪ D₂))) :=
    evSmall.and ((disjoint_sample hD₁c hD₂c hDD).and
      (evA.and (evP.and (evQ.and evO))))
  obtain ⟨e, ⟨he, he1⟩, hBB, hAA', hPB, hQB, hOB⟩ := ev.exists
  let N := approxBoxRadius e M
  let index x := approxIndex e (coordinates x)
  have box {S : Set Plane} (hS : S ⊆ closedBall c R) : sample e S ⊆ LatBox (N - 1) :=
    approxSample_subset_inner he (by rintro _ ⟨x, hx, rfl⟩; exact hbound (hS hx))
  have boxMono : LatBox (N - 1) ⊆ LatBox N := fun _ hx =>
    ⟨hx.1.trans (by omega), hx.2.trans (by omega)⟩
  have mono {S T : Set Plane} (hST : S ⊆ T) : sample e S ⊆ sample e T :=
    approxSample_mono (image_mono hST)
  have conn {S : Set Plane} (hS : IsPreconnected S) : LatConnected (sample e S) :=
    approxSample_connected he (hS.image _ coordinates.continuous.continuousOn)
  have mem {S : Set Plane} {x : Plane} (hx : x ∈ S) : index x ∈ sample e S :=
    approxIndex_mem_sample he (mem_image_of_mem coordinates hx)
  let u i := radial p (b i) (1 / 2)
  let v i := radial q (d i) (1 / 2)
  let w i := radial c (a i) (L i)
  have hu i : u i ∈ U i := ⟨1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hv i : v i ∈ V i := ⟨1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hw i : w i ∈ O i := ⟨L i, ⟨hL i, le_rfl⟩, rfl⟩
  refine approx_lattice_of_routes hlat (conn (convex_closedBall p _).isPreconnected)
    (conn (convex_closedBall q _).isPreconnected) (box hD₁R) (box hD₂R) hBB hAA'
    (fun i => mono (show P i ⊆ A i from subset_union_left.trans subset_union_left))
    (fun i => mono (show Q i ⊆ A i from (union_subset
      (subset_union_left.trans subset_union_left) subset_union_right).trans subset_union_left))
    (fun i => mono (show O i ⊆ A i from subset_union_right))
    (fun i => (box (hP₀ i)).trans boxMono) (fun i => (box (hQ₀ i)).trans boxMono)
    hPB hQB (fun i => (hOB i).mono_right (union_subset
      (mono subset_union_left) (mono subset_union_right)))
    (s := fun i => index (a i)) (p := fun i => index (u i)) (q := fun i => index (v i))
    (o := fun i => index (w i)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact conn (hPc i) _ (mem (Or.inl (hCa i))) _ (mem (Or.inr (hu i)))
  · intro i
    exact mem (show u i ∈ D₁ from mem_closedBall.mpr
      ((radial_dist (hbs i) (by norm_num)).trans_le (by linarith only [])))
  · intro i
    exact conn (hQc i) _ (mem (Or.inl (hCa i))) _ (mem (Or.inr (hv i)))
  · intro i
    exact mem (show v i ∈ D₂ from mem_closedBall.mpr
      ((radial_dist (hds i) (by norm_num)).trans_le (by linarith only [])))
  · intro i
    exact conn (hOc i) _ (mem (haO i)) _ (mem (hw i))
  · intro i
    exact approxIndex_not_mem_box he he1 (hfar i)

end FPPFluctuations.Planar
