/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.HewittBernsteinTPD
public import LeanPool.TopologyByExample.Theorems.OpenPartMetacompact

/-!
# K-modified Hewitt condensed Bernstein TPD corkscrew

We construct a Urysohn, non-regular, strongly connected, locally connected, totally path
disconnected, countably metacompact space
`TopologyByExample.KModifiedHewittBernsteinTPD.Space`.

Inside level `0` of copy `0` of `HewittBernsteinTPD.Point`, take the interior point
`basePt = (0, 0, baseLevel)` and a sequence `seqSet` of Bernstein points lying in pairwise disjoint
open annuli converging to `basePt`. First form the regular, locally connected, totally path
disconnected Hewitt condensation `Base` whose attachment map enumerates all ordered pairs of points
outside `seqSet`. Then refine the topology of `Base` by declaring `seqSet` closed (`U` is open iff
`U = V ∪ (W \ seqSet)` for `Base`-open `V, W`).

* Being finer than the regular Hausdorff space `Base`, `Space` is Urysohn (`T25Space`) and totally
  path disconnected (`TotallyPathDisconnectedSpace`).
* `seqSet` is closed in `Space` and excludes `origin`, yet every pair of open neighbourhoods of
  `origin` and `seqSet` meet near `seqLevel n` for large `n`, so `Space` is not regular.
* Every corkscrew copy with index `i ≠ 0` misses `seqSet` and remains continuous into `Space`, so
  every continuous real function is constant on `Space \ seqSet` and by density constant on `Space`.
* On `Space \ {origin}`, `seqSet` is already closed in `Base`, so the subspace topology agrees with
  `Base \ {⟨basePt⟩}` (yielding local connectedness off `origin` and countable metacompactness via
  `countablyMetacompactSpace_of_open_of_countablyCompact_compl`). At `origin`, a boundary-bumping
  argument shows that deleting the converging sequence from a small open ball around `basePlane`
  leaves a connected Bernstein subset, so the connected component of `⟨basePt⟩` in `W \ seqSet`
  becomes an open connected neighbourhood of `origin` inside `O`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal

namespace TopologyByExample.KModifiedHewittBernsteinTPD

open DoubleJones
open BernsteinTPDCorkscrew (Level toPlane ofCarrier axis gluing slot_of_pos_snd)
open HewittBernsteinTPD

/-! ### Boundary bumping and connectedness of a Bernstein ball minus a converging sequence -/

/-- Every nondegenerate compact connected subset of `ℝ × ℝ` contains a nondegenerate closed
connected subset disjoint from any given finite set `F`. -/
private theorem exists_closedConnected_subset_sdiff_finite {K F : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hc : IsPreconnected K) (hnt : K.Nontrivial) (hF : F.Finite) :
    ∃ C : BernsteinPlane.ClosedConnected, C.val ⊆ K \ F := by
  have hKF : (K \ F).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hKfin : K.Finite := hF.subset hemp
    let _ : Finite K := hKfin.to_subtype
    have hcard := BernsteinPlane.cardinal_member ⟨K, hK.isClosed, hc, hnt⟩
    have hlt : #K < ℵ₀ := Cardinal.lt_aleph0_of_finite K
    have hle : ℵ₀ ≤ 𝔠 := Cardinal.aleph0_le_continuum
    exact (hlt.trans_le hle).ne hcard
  obtain ⟨y, hyK, hyF⟩ := hKF
  obtain ⟨y', hy'K, hy'ne⟩ := hnt.exists_ne y
  have hopen : IsOpen ((F ∪ {y'})ᶜ : Set (ℝ × ℝ)) :=
    (hF.union (finite_singleton y')).isClosed.isOpen_compl
  have hy_mem : y ∈ (F ∪ {y'})ᶜ := by
    rintro (h | rfl)
    · exact hyF h
    · exact hy'ne rfl
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen y hy_mem
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hcb_sub : Metric.closedBall y ρ ⊆ (F ∪ {y'})ᶜ :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrsub
  let M : Set (ℝ × ℝ) := K ∩ Metric.closedBall y ρ
  have hM_comp : IsCompact M := hK.inter_right Metric.isClosed_closedBall
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hM_comp
  let yM : M := ⟨y, hyK, Metric.mem_closedBall_self hρ.le⟩
  let C : Set (ℝ × ℝ) := Subtype.val '' connectedComponent yM
  have hC_cl : IsClosed C :=
    ((isClosed_connectedComponent (x := yM)).isCompact.image continuous_subtype_val).isClosed
  have hC_conn : IsPreconnected C :=
    isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  have hC_sub : C ⊆ K \ F := by
    rintro _ ⟨z, -, rfl⟩
    exact ⟨z.property.1, fun hzF ↦ hcb_sub z.property.2 (Or.inl hzF)⟩
  have hC_nt : C.Nontrivial := by
    by_contra hnot
    have hsub : C.Subsingleton := fun a ha b hb ↦ by
      by_contra hab
      exact hnot ⟨a, ha, b, hb, hab⟩
    have hcomp_eq : connectedComponent yM = {yM} := by
      ext z
      constructor
      · intro hz
        have hzeq : z.val = y :=
          hsub ⟨z, hz, rfl⟩ ⟨yM, mem_connectedComponent, rfl⟩
        exact Subtype.ext hzeq
      · rintro rfl
        exact mem_connectedComponent
    let B : Set M := {z : M | dist z.val y = ρ}
    have hB_cl : IsClosed B :=
      isClosed_eq (continuous_subtype_val.dist continuous_const) continuous_const
    have hB_disj : Disjoint B (⋂ s : {s : Set M // IsClopen s ∧ yM ∈ s}, s.val) := by
      rw [← connectedComponent_eq_iInter_isClopen yM, hcomp_eq]
      refine disjoint_left.mpr fun z hzB hz1 ↦ ?_
      have hzeq : z = yM := hz1
      subst hzeq
      have h0 : dist y y = ρ := hzB
      rw [dist_self] at h0
      linarith
    obtain ⟨fin, hfin⟩ := hB_cl.isCompact.elim_finite_subfamily_closed
      (fun s : {s : Set M // IsClopen s ∧ yM ∈ s} ↦ s.val)
      (fun s ↦ s.property.1.isClosed) hB_disj
    let W : Set M := ⋂ s ∈ fin, s.val
    have hW_clopen : IsClopen W := isClopen_biInter_finset fun s _ ↦ s.property.1
    have hyM_W : yM ∈ W := mem_iInter₂.mpr fun s _ ↦ s.property.2
    have hW_ball : ∀ z ∈ W, dist z.val y < ρ := by
      intro z hzW
      have hle : dist z.val y ≤ ρ := Metric.mem_closedBall.mp z.property.2
      have hne : dist z.val y ≠ ρ := fun heq ↦ disjoint_left.mp hfin heq hzW
      exact lt_of_le_of_ne hle hne
    obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.mp hW_clopen.isOpen
    have hW_img_cl : IsClosed (Subtype.val '' W) :=
      (hW_clopen.isClosed.isCompact.image continuous_subtype_val).isClosed
    let U : Set (ℝ × ℝ) := U₀ ∩ Metric.ball y ρ
    let V : Set (ℝ × ℝ) := (Subtype.val '' W)ᶜ
    have hU_open : IsOpen U := hU₀_open.inter Metric.isOpen_ball
    have hV_open : IsOpen V := hW_img_cl.isOpen_compl
    have hcover : K ⊆ U ∪ V := by
      intro z hzK
      by_cases hzW : z ∈ Subtype.val '' W
      · obtain ⟨w, hwW, rfl⟩ := hzW
        have hwU₀ : w.val ∈ U₀ := by
          have : w ∈ Subtype.val ⁻¹' U₀ := hU₀_eq.symm ▸ hwW
          exact this
        exact Or.inl ⟨hwU₀, hW_ball w hwW⟩
      · exact Or.inr hzW
    have hyU : y ∈ U := by
      have hyU₀ : y ∈ U₀ := by
        have : yM ∈ Subtype.val ⁻¹' U₀ := hU₀_eq.symm ▸ hyM_W
        exact this
      exact ⟨hyU₀, Metric.mem_ball_self hρ⟩
    have hy'V : y' ∈ V := by
      rintro ⟨w, -, hw⟩
      exact hcb_sub (hw ▸ w.property.2) (Or.inr rfl)
    obtain ⟨z, hzK, ⟨hzU₀, hzball⟩, hzV⟩ :=
      hc U V hU_open hV_open hcover ⟨y, hyK, hyU⟩ ⟨y', hy'K, hy'V⟩
    let zM : M := ⟨z, hzK, Metric.mem_closedBall.mpr (Metric.mem_ball.mp hzball).le⟩
    have hzM_W : zM ∈ W := hU₀_eq ▸ hzU₀
    exact hzV ⟨zM, hzM_W, rfl⟩
  exact ⟨⟨C, hC_cl, hC_conn, hC_nt⟩, hC_sub⟩

/-- Deleting a converging sequence (excluding its limit) from the intersection of
`BernsteinPlane.carrier` with an open convex plane set preserves preconnectedness. -/
private theorem isPreconnected_carrier_inter_open_convex_sdiff_range {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hcO : Convex ℝ O) {p₀ : ℝ × ℝ} (hp₀_car : p₀ ∈ BernsteinPlane.carrier)
    {seq : ℕ → ℝ × ℝ} (htend : Tendsto seq atTop (𝓝 p₀))
    (hne : ∀ n, seq n ≠ p₀) :
    IsPreconnected ((BernsteinPlane.carrier ∩ O) \ range seq) := by
  let S : Set (ℝ × ℝ) := (BernsteinPlane.carrier ∩ O) \ range seq
  have hS_meets_open : ∀ G : Set (ℝ × ℝ), IsOpen G → G ⊆ O → G.Nonempty → (G ∩ S).Nonempty := by
    intro G hG hGO ⟨x, hxG⟩
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hG x hxG
    have hex_ne : ∃ x₁ ∈ G, x₁ ≠ p₀ := by
      by_cases hxp : x = p₀
      · refine ⟨(x.1 + r / 2, x.2), hrsub ?_, ?_⟩
        · rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          have hsub : x.1 + r / 2 - x.1 = r / 2 := by ring
          rw [hsub, abs_of_pos (half_pos hr)]
          exact half_lt_self hr
        · intro heq
          have h1 := congrArg Prod.fst heq
          dsimp at h1
          rw [hxp] at h1
          linarith
      · exact ⟨x, hxG, hxp⟩
    obtain ⟨x₁, hx₁G, hx₁ne⟩ := hex_ne
    obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.isOpen_iff.mp hG x₁ hx₁G
    let δ : ℝ := min r₁ (dist x₁ p₀ / 2)
    have hδ : 0 < δ := lt_min hr₁ (half_pos (dist_pos.mpr hx₁ne))
    have hδ_le_r₁ : δ ≤ r₁ := min_le_left _ _
    have hδ_lt_half : δ ≤ dist x₁ p₀ / 2 := min_le_right _ _
    have hdisj_balls : Disjoint (Metric.ball x₁ δ) (Metric.ball p₀ δ) := by
      refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      have htri : dist x₁ p₀ ≤ dist x₁ z + dist z p₀ := dist_triangle x₁ z p₀
      have h1 : dist x₁ z < δ := by simpa [dist_comm] using Metric.mem_ball.mp hz1
      have h2 : dist z p₀ < δ := Metric.mem_ball.mp hz2
      linarith
    have hev : ∀ᶠ n in atTop, seq n ∈ Metric.ball p₀ δ :=
      htend.eventually (Metric.ball_mem_nhds p₀ hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let F₁ : Set (ℝ × ℝ) := seq '' (Finset.range N : Set ℕ)
    have hF₁_fin : F₁.Finite := (Finset.finite_toSet (Finset.range N)).image seq
    let G' : Set (ℝ × ℝ) := Metric.ball x₁ δ \ F₁
    have hG'_open : IsOpen G' := Metric.isOpen_ball.sdiff hF₁_fin.isClosed
    have hG'_ne : G'.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have hfin : (Metric.ball x₁ δ).Finite := hF₁_fin.subset hemp
      have hinf : (Metric.ball x₁ δ).Infinite := by
        refine ((Set.Ioo_infinite hδ).image (f := fun t : ℝ ↦ (x₁.1 + t, x₁.2)) ?_).mono ?_
        · intro a _ b _ hab
          have h1 := congrArg Prod.fst hab
          dsimp at h1
          linarith
        · rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          have hsub : x₁.1 + t - x₁.1 = t := by ring
          rw [hsub, abs_of_pos ht0]
          exact htδ
      exact hinf hfin
    obtain ⟨z, hzG', hzcar⟩ := BernsteinPlane.dense_carrier.inter_open_nonempty G' hG'_open hG'_ne
    have hzG : z ∈ G := hr₁sub (Metric.ball_subset_ball hδ_le_r₁ hzG'.1)
    have hz_notSeq : z ∉ range seq := by
      rintro ⟨n, rfl⟩
      by_cases hn : n < N
      · exact hzG'.2 ⟨n, Finset.mem_range.mpr hn, rfl⟩
      · exact disjoint_left.mp hdisj_balls hzG'.1 (hN n (not_lt.mp hn))
    exact ⟨z, hzG, ⟨hzcar, hGO hzG⟩, hz_notSeq⟩
  intro U V hU hV hcover hSU hSV
  by_contra hempty
  have hd : Disjoint (U ∩ O) (V ∩ O) := by
    refine disjoint_left.mpr fun x hxU hxV ↦ ?_
    obtain ⟨z, hzG, hzS⟩ := hS_meets_open ((U ∩ V) ∩ O) ((hU.inter hV).inter hO)
      inter_subset_right ⟨x, ⟨hxU.1, hxV.1⟩, hxU.2⟩
    exact hempty ⟨z, hzS, hzG.1⟩
  obtain ⟨a, haS, haU⟩ := hSU
  obtain ⟨b, hbS, hbV⟩ := hSV
  obtain ⟨K, hK, hc, hnt, hsub, hKO⟩ := PlaneRectangle.exists_compact_connected_outside_within
    (hU.inter hO) (hV.inter hO) ⟨a, haU, haS.1.2⟩ ⟨b, hbV, hbS.1.2⟩ hd
    hO hcO inter_subset_right inter_subset_right
  have hK_car_sub : K ∩ BernsteinPlane.carrier ⊆ range seq := by
    rintro z ⟨hzK, hzcar⟩
    by_contra hznot
    have hzS : z ∈ S := ⟨⟨hzcar, hKO hzK⟩, hznot⟩
    rcases hcover hzS with hzU | hzV
    · exact hsub hzK (Or.inl ⟨hzU, hKO hzK⟩)
    · exact hsub hzK (Or.inr ⟨hzV, hKO hzK⟩)
  have hp₀_notK : p₀ ∉ K := by
    intro hp₀K
    obtain ⟨n, hn⟩ := hK_car_sub ⟨hp₀K, hp₀_car⟩
    exact hne n hn
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl p₀ hp₀_notK
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds p₀ hδ))
  let F : Set (ℝ × ℝ) := seq '' (Finset.range N : Set ℕ)
  have hF_fin : F.Finite := (Finset.finite_toSet (Finset.range N)).image seq
  obtain ⟨C, hCsub⟩ := exists_closedConnected_subset_sdiff_finite hK hc hnt hF_fin
  obtain ⟨z, hzC, hzcar⟩ := BernsteinPlane.meets C
  have hzKF := hCsub hzC
  obtain ⟨n, rfl⟩ := hK_car_sub ⟨hzKF.1, hzcar⟩
  by_cases hn : n < N
  · exact hzKF.2 ⟨n, Finset.mem_range.mpr hn, rfl⟩
  · exact hδsub (hN n (not_lt.mp hn)) hzKF.1

/-! ### The converging sequence of Bernstein points in pairwise disjoint annuli -/

/-- The `n`-th open annulus around `basePlane` with radii `1 / (n + 3)` and `1 / (n + 2)`. -/
def annulus (n : ℕ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 1 / ((n : ℝ) + 3) < dist q basePlane ∧ dist q basePlane < 1 / ((n : ℝ) + 2)}

private theorem isOpen_annulus (n : ℕ) : IsOpen (annulus n) :=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

/-- Every annulus around `basePlane` meets `BernsteinPlane.carrier`. -/
theorem exists_seqPlane (n : ℕ) :
    ∃ q : ℝ × ℝ, q ∈ annulus n ∧ q ∈ BernsteinPlane.carrier := by
  let r : ℝ := (1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 2)) / 2
  have hlt : (1 : ℝ) / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hr_pos : 0 < r := by positivity
  have hr_gt : 1 / ((n : ℝ) + 3) < r := by dsimp [r]; linarith
  have hr_lt : r < 1 / ((n : ℝ) + 2) := by dsimp [r]; linarith
  have hmem : (basePlane.1 + r, basePlane.2) ∈ annulus n := by
    change 1 / ((n : ℝ) + 3) < dist (basePlane.1 + r, basePlane.2) basePlane ∧
      dist (basePlane.1 + r, basePlane.2) basePlane < 1 / ((n : ℝ) + 2)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    have hsub : basePlane.1 + r - basePlane.1 = r := by ring
    rw [hsub, abs_of_pos hr_pos]
    exact ⟨hr_gt, hr_lt⟩
  exact BernsteinPlane.dense_carrier.inter_open_nonempty (annulus n) (isOpen_annulus n)
    ⟨(basePlane.1 + r, basePlane.2), hmem⟩

/-- The `n`-th plane point of the sequence converging to `basePlane`. -/
def seqPlane (n : ℕ) : ℝ × ℝ := (exists_seqPlane n).choose

private theorem seqPlane_mem_annulus (n : ℕ) : seqPlane n ∈ annulus n :=
  (exists_seqPlane n).choose_spec.1

/-- Each point `seqPlane n` lies in `BernsteinPlane.carrier`. -/
theorem seqPlane_mem_carrier (n : ℕ) : seqPlane n ∈ BernsteinPlane.carrier :=
  (exists_seqPlane n).choose_spec.2

/-- Each point `seqPlane n` has strictly positive second coordinate. -/
theorem seqPlane_snd_pos (n : ℕ) : 0 < (seqPlane n).2 := by
  have hlt : dist (seqPlane n) basePlane < 1 / ((n : ℝ) + 2) := (seqPlane_mem_annulus n).2
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd2 : dist (seqPlane n).2 basePlane.2 < 1 / 2 :=
    (max_lt_iff.mp (by simpa [Prod.dist_eq] using hlt.trans_le hle)).2
  rw [Real.dist_eq, abs_lt] at hd2
  linarith [one_lt_basePlane_snd, hd2.1]

private theorem seqPlane_ne_basePlane (n : ℕ) : seqPlane n ≠ basePlane := by
  intro h
  have hgt : 1 / ((n : ℝ) + 3) < dist (seqPlane n) basePlane := (seqPlane_mem_annulus n).1
  rw [h, dist_self] at hgt
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
  linarith

private theorem mem_annulus_eq_of_mem_range {n m : ℕ} (hm : seqPlane m ∈ annulus n) : m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (m : ℝ) + 3 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hlt 2
    have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 3) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith [hm.2, (seqPlane_mem_annulus m).1]
  · have h1 : (n : ℝ) + 3 ≤ (m : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hgt 2
    have h2 : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 3) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith [hm.1, (seqPlane_mem_annulus m).2]

private theorem tendsto_seqPlane : Tendsto seqPlane atTop (𝓝 basePlane) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((N : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (seqPlane_mem_annulus n).2.trans (h1.trans hN)

/-- The `n`-th point of the sequence in `Level` converging to `baseLevel`. -/
def seqLevel (n : ℕ) : Level :=
  ofCarrier (seqPlane_snd_pos n).le (seqPlane_mem_carrier n)

@[simp]
private theorem toPlane_seqLevel (n : ℕ) : toPlane (seqLevel n) = seqPlane n :=
  BernsteinTPDCorkscrew.toPlane_ofCarrier _ _

/-- The sequence `{seqLevel n | n : ℕ}` inside `Level`. -/
def seqLevelSet : Set Level := range seqLevel

/-- The sequence inside level `0` of copy `0` in `Point`. -/
def seqPoint : Set Point :=
  {x : Point | x.index = 0 ∧ x.level = 0 ∧ x.coord ∈ seqLevelSet}

/-- Ordinary points outside `seqPoint`. -/
abbrev OffSeq := {x : Point // x ∉ seqPoint}

/-- `basePt` does not lie in `seqPoint`. -/
theorem basePt_notMem_seqPoint : basePt ∉ seqPoint := by
  rintro ⟨-, -, n, hn⟩
  have h := congrArg toPlane hn
  dsimp only [basePt] at h
  rw [toPlane_seqLevel, toPlane_baseLevel] at h
  exact seqPlane_ne_basePlane n h

/-- The complement of `seqPoint` still has cardinality continuum. -/
theorem cardinal_offSeq : #OffSeq = 𝔠 := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans cardinal_point.le
  · calc 𝔠 = #ℝ := Cardinal.mk_real.symm
      _ ≤ #OffSeq := Cardinal.mk_le_of_injective
          (f := fun r : ℝ ↦ (⟨⟨1, 0, axis r⟩, fun h ↦ one_ne_zero h.1⟩ : OffSeq))
          fun r s h ↦ BernsteinTPDCorkscrew.axis_injective
            (congrArg (fun z : OffSeq ↦ z.val.coord) h)

/-- A fixed bijection enumerating ordered pairs of points outside `seqPoint` by `ℝ`. -/
def pairsOffSeq : ℝ ≃ OffSeq × OffSeq :=
  Classical.choice (Cardinal.eq.mp (by
    rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_uzero, cardinal_offSeq,
      Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]))

/-- The attachment map assigning every corkscrew's ends to points outside `seqPoint`. -/
def attachOffSeq (i : ℝ) : Point × Point :=
  ((pairsOffSeq i).1.val, (pairsOffSeq i).2.val)

/-- The underlying regular condensed corkscrew before declaring `seqSet` closed. -/
abbrev Base := Condensed attachOffSeq

/-- The sequence `seqPoint` viewed as a subset of `Base`. -/
def seqSet : Set Base := {x : Base | x.toPoint ∈ seqPoint}

private theorem basePt_notMem_seqSet : (⟨basePt⟩ : Base) ∉ seqSet :=
  basePt_notMem_seqPoint

private theorem seqLevel_slot (n : ℕ) : gluing.slot 0 (seqLevel n) = 0 :=
  slot_of_pos_snd 0 (by rw [toPlane_seqLevel]; exact seqPlane_snd_pos n)

private theorem baseLevel_slot : gluing.slot 0 baseLevel = 0 :=
  slot_of_pos_snd 0 (by rw [toPlane_baseLevel]; linarith [one_lt_basePlane_snd])

private theorem copy_chart_seqLevel (n : ℕ) :
    copy attachOffSeq 0 (gluing.chart 0 (seqLevel n)) ∈ seqSet := by
  change (⟨0, gluing.slot 0 (seqLevel n), seqLevel n⟩ : Point) ∈ seqPoint
  rw [seqLevel_slot]
  exact ⟨rfl, rfl, n, rfl⟩

private theorem copy_chart_baseLevel :
    copy attachOffSeq 0 (gluing.chart 0 baseLevel) = (⟨basePt⟩ : Base) := by
  apply Condensed.ext
  change (⟨0, gluing.slot 0 baseLevel, baseLevel⟩ : Point) = basePt
  rw [baseLevel_slot]
  rfl

private theorem copy_avoid_seqSet {i : ℝ} (hi : i ≠ 0) (t : BernsteinTPDCorkscrew.Space) :
    copy attachOffSeq i t ∉ seqSet := by
  cases t with
  | neg => exact (pairsOffSeq i).2.property
  | pos => exact (pairsOffSeq i).1.property
  | point k w => exact fun h ↦ hi h.1

private theorem tendsto_seqLevel : Tendsto seqLevel atTop (𝓝 baseLevel) := by
  let U : Set Level := {p : Level | 0 < (toPlane p).2}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    (continuous_snd.comp BernsteinTPDCorkscrew.continuous_toPlane)
  have hbaseU : baseLevel ∈ U := by
    change 0 < (toPlane baseLevel).2
    rw [toPlane_baseLevel]
    linarith [one_lt_basePlane_snd]
  have hseqU (n : ℕ) : seqLevel n ∈ U := by
    change 0 < (toPlane (seqLevel n)).2
    rw [toPlane_seqLevel]
    exact seqPlane_snd_pos n
  have htendU : Tendsto (fun n : ℕ ↦ (⟨seqLevel n, hseqU n⟩ : U)) atTop
      (𝓝 (⟨baseLevel, hbaseU⟩ : U)) := by
    rw [BernsteinTPDCorkscrew.isEmbedding_toPlane_upper.isInducing.tendsto_nhds_iff]
    simpa [Function.comp_def] using tendsto_seqPlane
  exact (continuous_subtype_val.tendsto ⟨baseLevel, hbaseU⟩).comp htendU

private theorem isClosed_insert_seqLevelSet :
    IsClosed (insert baseLevel seqLevelSet) := by
  have hcomp : IsCompact (insert baseLevel seqLevelSet) := by
    simpa [seqLevelSet] using tendsto_seqLevel.isCompact_insert_range
  exact hcomp.isClosed

private theorem isClosed_insert_seqSet :
    IsClosed (insert (⟨basePt⟩ : Base) seqSet) := by
  have heq : insert (⟨basePt⟩ : Base) seqSet =
      (copy attachOffSeq 0 ∘ gluing.chart 0) '' insert baseLevel seqLevelSet := by
    ext x
    constructor
    · rintro (rfl | hx)
      · exact ⟨baseLevel, mem_insert _ _, copy_chart_baseLevel⟩
      · obtain ⟨hi, hl, n, hn⟩ := hx
        refine ⟨seqLevel n, mem_insert_of_mem _ ⟨n, rfl⟩, ?_⟩
        apply Condensed.ext
        apply Point.ext
        · exact hi.symm
        · change gluing.slot 0 (seqLevel n) = x.toPoint.level
          rw [seqLevel_slot, hl]
        · exact hn
    · rintro ⟨p, rfl | ⟨n, rfl⟩, rfl⟩
      · exact Or.inl copy_chart_baseLevel
      · exact Or.inr (copy_chart_seqLevel n)
  rw [heq]
  exact (closedEmbedding_chart 0 0).isClosedMap _ isClosed_insert_seqLevelSet

/-- Every open neighbourhood of `seqPlane n` in `ℝ × ℝ` contains a point of `Level` outside
`seqLevelSet`. -/
private theorem exists_level_in_open_sdiff_seqLevelSet (n : ℕ) {G : Set (ℝ × ℝ)} (hG : IsOpen G)
    (hnG : seqPlane n ∈ G) :
    ∃ p : Level, toPlane p ∈ G ∧ p ∉ seqLevelSet := by
  let H : Set (ℝ × ℝ) := (G ∩ annulus n) \ {seqPlane n}
  have hH_open : IsOpen H := (hG.inter (isOpen_annulus n)).sdiff isClosed_singleton
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (hG.inter (isOpen_annulus n)) (seqPlane n)
    ⟨hnG, seqPlane_mem_annulus n⟩
  have hH_ne : H.Nonempty := by
    refine ⟨((seqPlane n).1 + r / 2, (seqPlane n).2), hrsub ?_, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      have hsub : (seqPlane n).1 + r / 2 - (seqPlane n).1 = r / 2 := by ring
      rw [hsub, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · intro heq
      have h1 := congrArg Prod.fst heq
      dsimp at h1
      linarith
  obtain ⟨q, ⟨⟨hqG, hqA⟩, hqne⟩, hqcar⟩ :=
    BernsteinPlane.dense_carrier.inter_open_nonempty H hH_open hH_ne
  have hq_pos : 0 < q.2 := by
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hd2 : dist q.2 basePlane.2 < 1 / 2 :=
      (max_lt_iff.mp (by simpa [Prod.dist_eq] using hqA.2.trans_le hle)).2
    rw [Real.dist_eq, abs_lt] at hd2
    linarith [one_lt_basePlane_snd, hd2.1]
  let p : Level := ofCarrier hq_pos.le hqcar
  refine ⟨p, by rwa [BernsteinTPDCorkscrew.toPlane_ofCarrier], ?_⟩
  rintro ⟨m, hm⟩
  have hmq : seqPlane m = q := by
    have h := congrArg toPlane hm
    rwa [toPlane_seqLevel, BernsteinTPDCorkscrew.toPlane_ofCarrier] at h
  have hmn : m = n := mem_annulus_eq_of_mem_range (hmq.symm ▸ hqA)
  exact hqne (hmq.symm.trans (congrArg seqPlane hmn))

/-! ### The K-modified space -/

/-- The K-modified Hewitt condensed Bernstein TPD corkscrew: the underlying set of `Base` equipped
with the finer topology in which `seqSet` is closed. -/
@[ext]
structure Space where
  /-- The underlying point of `Base`. -/
  toBase : Base

private theorem toBase_injective : Function.Injective Space.toBase :=
  fun _ _ h ↦ Space.ext h

instance : TopologicalSpace Space where
  IsOpen U := ∃ V W : Set Base, IsOpen V ∧ IsOpen W ∧
    Space.mk ⁻¹' U = V ∪ (W \ seqSet)
  isOpen_univ := ⟨univ, ∅, isOpen_univ, isOpen_empty, by simp⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    obtain ⟨V₁, W₁, hV₁, hW₁, he₁⟩ := h₁
    obtain ⟨V₂, W₂, hV₂, hW₂, he₂⟩ := h₂
    refine ⟨V₁ ∩ V₂, (V₁ ∩ W₂) ∪ (W₁ ∩ V₂) ∪ (W₁ ∩ W₂),
      hV₁.inter hV₂, ((hV₁.inter hW₂).union (hW₁.inter hV₂)).union (hW₁.inter hW₂), ?_⟩
    rw [preimage_inter, he₁, he₂]
    ext x
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    tauto
  isOpen_sUnion S hS := by
    choose V W hV hW he using fun s : S ↦ hS s.val s.property
    refine ⟨⋃ s : S, V s, ⋃ s : S, W s, isOpen_iUnion hV, isOpen_iUnion hW, ?_⟩
    ext x
    simp only [mem_preimage, mem_sUnion, mem_union, Set.mem_sdiff, mem_iUnion]
    constructor
    · rintro ⟨s, hs, hx⟩
      have hx' : x ∈ V ⟨s, hs⟩ ∪ (W ⟨s, hs⟩ \ seqSet) := he ⟨s, hs⟩ ▸ hx
      rcases hx' with h | ⟨hw, hnot⟩
      · exact Or.inl ⟨⟨s, hs⟩, h⟩
      · exact Or.inr ⟨⟨⟨s, hs⟩, hw⟩, hnot⟩
    · rintro (⟨s, h⟩ | ⟨⟨s, hw⟩, hnot⟩)
      · have hmem : x ∈ Space.mk ⁻¹' s.val := (he s).symm ▸ Or.inl h
        exact ⟨s.val, s.property, hmem⟩
      · have hmem : x ∈ Space.mk ⁻¹' s.val := (he s).symm ▸ Or.inr ⟨hw, hnot⟩
        exact ⟨s.val, s.property, hmem⟩

instance : Nonempty Space := ⟨⟨⟨⟨0, 0, axis 0⟩⟩⟩⟩

instance : Nontrivial Space :=
  ⟨⟨⟨⟨⟨0, 0, axis 0⟩⟩⟩, ⟨⟨⟨0, 1, axis 0⟩⟩⟩,
    fun h ↦ (by norm_num : (0 : ℤ) ≠ 1) (congrArg (fun x ↦ x.toBase.toPoint.level) h)⟩⟩

/-- `Space` is not subsingleton. -/
theorem not_subsingleton : ¬Subsingleton Space :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-- Open sets in `Space` have the form `V ∪ (W \ seqSet)` for `Base`-open `V, W`. -/
theorem isOpen_iff {U : Set Space} :
    IsOpen U ↔ ∃ V W : Set Base, IsOpen V ∧ IsOpen W ∧
      Space.mk ⁻¹' U = V ∪ (W \ seqSet) := Iff.rfl

/-- The identity map to `Base` is continuous (the K-modified topology is finer than `Base`). -/
theorem continuous_toBase : Continuous Space.toBase :=
  continuous_def.mpr fun V hV ↦ ⟨V, ∅, hV, isOpen_empty, by ext x; simp⟩

/-- The distinguished base point `(0, 0, baseLevel)` in `Space`. -/
def origin : Space := ⟨⟨basePt⟩⟩

/-! ### Separation axioms and total path disconnectedness -/

/-- Because the topology is finer than the regular Hausdorff space `Base`, `Space` is Urysohn. -/
theorem t25Space : T25Space Space := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hne : x.toBase ≠ y.toBase := fun h ↦ hxy (Space.ext h)
  have hdisj : Disjoint ((𝓝 x.toBase).lift' closure) ((𝓝 y.toBase).lift' closure) :=
    disjoint_lift'_closure_nhds.mpr hne
  exact (tendsto_lift'_closure_nhds continuous_toBase x).disjoint hdisj
    (tendsto_lift'_closure_nhds continuous_toBase y)

/-- Being finer than the totally path disconnected space `Base`, `Space` is totally path
disconnected. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace Space := by
  let _ : TotallyPathDisconnectedSpace Base := totallyPathDisconnectedSpace_condensed
  refine ⟨fun x y hxy ↦ ?_⟩
  exact toBase_injective (TotallyPathDisconnectedSpace.eq_of_joined _ _ (hxy.map continuous_toBase))

/-- `Space` is not regular: `Space.mk '' seqSet` is closed and excludes `origin`, yet every pair
of open neighbourhoods of `origin` and `Space.mk '' seqSet` intersect. -/
theorem not_regularSpace : ¬RegularSpace Space := by
  intro hreg
  have hK_cl : IsClosed (Space.mk '' seqSet) := by
    rw [← isOpen_compl_iff]
    refine ⟨∅, univ, isOpen_empty, isOpen_univ, ?_⟩
    ext x
    simp
  have horigin_notMem : origin ∉ Space.mk '' seqSet := by
    rintro ⟨y, hy, heq⟩
    have hyeq : y = ⟨basePt⟩ := congrArg Space.toBase heq
    exact basePt_notMem_seqSet (hyeq ▸ hy)
  obtain ⟨C, hCnhds, hCcl, hCK⟩ :=
    exists_mem_nhds_isClosed_subset (hK_cl.isOpen_compl.mem_nhds horigin_notMem)
  obtain ⟨U, hUC, hUo, horiginU⟩ := mem_nhds_iff.mp hCnhds
  obtain ⟨V₁, V₂, hV₁, hV₂, hUeq⟩ := isOpen_iff.mp hUo
  obtain ⟨W₁, W₂, hW₁, hW₂, hVeq⟩ := isOpen_iff.mp hCcl.isOpen_compl
  have horigin_V : (⟨basePt⟩ : Base) ∈ V₁ ∪ V₂ := by
    have hmem : (⟨basePt⟩ : Base) ∈ V₁ ∪ (V₂ \ seqSet) := hUeq ▸ horiginU
    rcases hmem with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hseq_W₁ : seqSet ⊆ W₁ := by
    intro y hy
    have hyC : Space.mk y ∈ Cᶜ := fun h ↦ hCK h ⟨y, hy, rfl⟩
    have hmem : y ∈ W₁ ∪ (W₂ \ seqSet) := hVeq ▸ hyC
    rcases hmem with h | ⟨-, hnot⟩
    · exact h
    · exact (hnot hy).elim
  let φ : Level → Base := copy attachOffSeq 0 ∘ gluing.chart 0
  have hφ_cont : Continuous φ := (closedEmbedding_chart 0 0).continuous
  have hopen_V : IsOpen (φ ⁻¹' (V₁ ∪ V₂)) := (hV₁.union hV₂).preimage hφ_cont
  have hbase_mem : baseLevel ∈ φ ⁻¹' (V₁ ∪ V₂) := by
    simpa [φ, copy_chart_baseLevel] using horigin_V
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_seqLevel.eventually (hopen_V.mem_nhds hbase_mem))
  have hn_in_V : φ (seqLevel N) ∈ V₁ ∪ V₂ := hN N le_rfl
  have hn_in_W₁ : φ (seqLevel N) ∈ W₁ := hseq_W₁ (copy_chart_seqLevel N)
  have hopen_both : IsOpen (φ ⁻¹' ((V₁ ∪ V₂) ∩ W₁)) :=
    ((hV₁.union hV₂).inter hW₁).preimage hφ_cont
  let Upper : Set Level := {p : Level | 0 < (toPlane p).2}
  have hseqU : seqLevel N ∈ Upper := by
    change 0 < (toPlane (seqLevel N)).2
    rw [toPlane_seqLevel]
    exact seqPlane_snd_pos N
  have hopen_sub : IsOpen ((Subtype.val : Upper → Level) ⁻¹' (φ ⁻¹' ((V₁ ∪ V₂) ∩ W₁))) :=
    hopen_both.preimage continuous_subtype_val
  rw [BernsteinTPDCorkscrew.isEmbedding_toPlane_upper.isInducing.isOpen_iff] at hopen_sub
  obtain ⟨G, hG_open, hG_eq⟩ := hopen_sub
  have hnG : seqPlane N ∈ G := by
    have hmem : (⟨seqLevel N, hseqU⟩ : Upper) ∈
        (fun p : Upper ↦ toPlane p.val) ⁻¹' G :=
      hG_eq.symm ▸ ⟨hn_in_V, hn_in_W₁⟩
    simpa [toPlane_seqLevel] using hmem
  obtain ⟨q, hqG, hqnot⟩ := exists_level_in_open_sdiff_seqLevelSet N
    (hG_open.inter (isOpen_lt continuous_const continuous_snd))
    ⟨hnG, seqPlane_snd_pos N⟩
  have hq_mem : φ q ∈ (V₁ ∪ V₂) ∩ W₁ :=
    (Set.ext_iff.mp hG_eq ⟨q, hqG.2⟩).mp hqG.1
  have hq_notSeq : φ q ∉ seqSet := fun h ↦ hqnot h.2.2
  have hq_in_U : Space.mk (φ q) ∈ U := by
    change φ q ∈ Space.mk ⁻¹' U
    rw [hUeq]
    rcases hq_mem.1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hq_notSeq⟩
  have hq_in_V : Space.mk (φ q) ∈ Cᶜ := by
    change φ q ∈ Space.mk ⁻¹' Cᶜ
    rw [hVeq]
    exact Or.inl hq_mem.2
  exact hq_in_V (hUC hq_in_U)

/-! ### Strong connectedness -/

private theorem continuous_mk_copy {i : ℝ} (hi : i ≠ 0) :
    Continuous (fun t : BernsteinTPDCorkscrew.Space ↦ Space.mk (copy attachOffSeq i t)) := by
  refine continuous_def.mpr fun U hU ↦ ?_
  obtain ⟨V, W, hV, hW, hUeq⟩ := isOpen_iff.mp hU
  have heq : (fun t ↦ Space.mk (copy attachOffSeq i t)) ⁻¹' U =
      copy attachOffSeq i ⁻¹' (V ∪ W) := by
    ext t
    change copy attachOffSeq i t ∈ Space.mk ⁻¹' U ↔ copy attachOffSeq i t ∈ V ∪ W
    rw [hUeq]
    have hnot := copy_avoid_seqSet hi t
    simp only [mem_union, Set.mem_sdiff, hnot, not_false_eq_true, and_true]
  rw [heq]
  exact (hV.union hW).preimage (continuous_copy i)

/-- `Space` is strongly connected: continuous real-valued functions are constant on `Space \ seqSet`
via the off-sequence corkscrew copies, and `Space \ seqSet` is dense in `Space`. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace Space := by
  refine ⟨fun f x y ↦ ?_⟩
  have hoff (u v : OffSeq) : f ⟨⟨u.val⟩⟩ = f ⟨⟨v.val⟩⟩ := by
    have hpair (a b : OffSeq) (hi : pairsOffSeq.symm (a, b) ≠ 0) :
        f ⟨⟨a.val⟩⟩ = f ⟨⟨b.val⟩⟩ := by
      let i := pairsOffSeq.symm (a, b)
      have h := BernsteinTPDCorkscrew.ideal_values_eq
        (f.comp ⟨fun t ↦ Space.mk (copy attachOffSeq i t), continuous_mk_copy hi⟩)
      change f ⟨copy attachOffSeq i .neg⟩ = f ⟨copy attachOffSeq i .pos⟩ at h
      simpa [i, copy, attachOffSeq] using h.symm
    by_cases h0 : pairsOffSeq.symm (u, v) ≠ 0
    · exact hpair u v h0
    · push Not at h0
      let S : Set ℝ := {0, u.val.index, v.val.index}
      have hex : ∃ r : ℝ, r ∉ S := by
        by_contra hall
        push Not at hall
        have huniv : S = univ := eq_univ_of_forall hall
        exact infinite_univ (huniv ▸ (by simp [S] : S.Finite))
      obtain ⟨r, hr⟩ := hex
      have hr0 : r ≠ 0 := fun h ↦ hr (by simp [S, h])
      have hru : r ≠ u.val.index := fun h ↦ hr (by simp [S, h])
      have hrv : r ≠ v.val.index := fun h ↦ hr (by simp [S, h])
      let w : OffSeq := ⟨⟨r, 0, axis 0⟩, fun h ↦ hr0 h.1⟩
      have huw : pairsOffSeq.symm (u, w) ≠ 0 := by
        intro h
        have heq := pairsOffSeq.symm.injective (h.trans h0.symm)
        exact hrv (congrArg (fun z : OffSeq ↦ z.val.index) (congrArg Prod.snd heq))
      have hwv : pairsOffSeq.symm (w, v) ≠ 0 := by
        intro h
        have heq := pairsOffSeq.symm.injective (h.trans h0.symm)
        exact hru (congrArg (fun z : OffSeq ↦ z.val.index) (congrArg Prod.fst heq))
      exact (hpair u w huw).trans (hpair w v hwv)
  have hconst (z : Space) : f z = f origin := by
    by_cases hz : z.toBase ∈ seqSet
    · obtain ⟨hi, hl, n, hn⟩ := hz
      have hzeq : z = Space.mk (copy attachOffSeq 0 (gluing.chart 0 (seqLevel n))) := by
        apply Space.ext
        apply Condensed.ext
        apply Point.ext
        · exact hi
        · change z.toBase.toPoint.level = gluing.slot 0 (seqLevel n)
          rw [seqLevel_slot, hl]
        · exact hn.symm
      have hex_k (k : ℕ) :
          ∃ p : Level, toPlane p ∈ Metric.ball (seqPlane n) (1 / ((k : ℝ) + 1)) ∩
            {q : ℝ × ℝ | 0 < q.2} ∧ p ∉ seqLevelSet :=
        exists_level_in_open_sdiff_seqLevelSet n
          (Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_snd))
          ⟨Metric.mem_ball_self (by positivity), seqPlane_snd_pos n⟩
      let pSeq (k : ℕ) : Level := (hex_k k).choose
      have hpSeq_ball (k : ℕ) : dist (toPlane (pSeq k)) (seqPlane n) < 1 / ((k : ℝ) + 1) :=
        (hex_k k).choose_spec.1.1
      have hpSeq_pos (k : ℕ) : 0 < (toPlane (pSeq k)).2 := (hex_k k).choose_spec.1.2
      have hpSeq_not (k : ℕ) : pSeq k ∉ seqLevelSet := (hex_k k).choose_spec.2
      let a (k : ℕ) : Space := Space.mk (copy attachOffSeq 0 (gluing.chart 0 (pSeq k)))
      have ha_notSeq (k : ℕ) : (a k).toBase.toPoint ∉ seqPoint := fun h ↦ hpSeq_not k h.2.2
      have hfa (k : ℕ) : f (a k) = f origin :=
        hoff ⟨(a k).toBase.toPoint, ha_notSeq k⟩ ⟨basePt, basePt_notMem_seqPoint⟩
      have htend_p : Tendsto pSeq atTop (𝓝 (seqLevel n)) := by
        let Upper : Set Level := {p : Level | 0 < (toPlane p).2}
        have hseqU : seqLevel n ∈ Upper := by
          change 0 < (toPlane (seqLevel n)).2
          rw [toPlane_seqLevel]
          exact seqPlane_snd_pos n
        have htend_plane : Tendsto (fun k ↦ toPlane (pSeq k)) atTop (𝓝 (seqPlane n)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          refine ⟨N, fun k hk ↦ (hpSeq_ball k).trans ?_⟩
          have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
            apply one_div_le_one_div_of_le (by positivity)
            have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          exact hle.trans_lt hN
        have htendU : Tendsto (fun k ↦ (⟨pSeq k, hpSeq_pos k⟩ : Upper)) atTop
            (𝓝 (⟨seqLevel n, hseqU⟩ : Upper)) := by
          rw [BernsteinTPDCorkscrew.isEmbedding_toPlane_upper.isInducing.tendsto_nhds_iff]
          simpa [Function.comp_def, toPlane_seqLevel] using htend_plane
        exact (continuous_subtype_val.tendsto ⟨seqLevel n, hseqU⟩).comp htendU
      have htend : Tendsto a atTop (𝓝 z) := by
        rw [tendsto_nhds]
        intro U hU hzU
        obtain ⟨V, W, hV, -, hUeq⟩ := isOpen_iff.mp hU
        have hz_seq : z.toBase ∈ seqSet := ⟨hi, hl, n, hn⟩
        have hzV : z.toBase ∈ V := by
          have hmem : z.toBase ∈ V ∪ (W \ seqSet) := hUeq ▸ hzU
          rcases hmem with h | ⟨-, hnot⟩
          · exact h
          · exact (hnot hz_seq).elim
        let φ : Level → Base := copy attachOffSeq 0 ∘ gluing.chart 0
        have hφ_cont : Continuous φ := (closedEmbedding_chart 0 0).continuous
        have hzeq_base : φ (seqLevel n) = z.toBase := congrArg Space.toBase hzeq.symm
        have htend_base : Tendsto (fun k ↦ (a k).toBase) atTop (𝓝 z.toBase) := by
          rw [← hzeq_base]
          exact (hφ_cont.tendsto (seqLevel n)).comp htend_p
        filter_upwards [htend_base.eventually (hV.mem_nhds hzV)] with k hk
        change (a k).toBase ∈ Space.mk ⁻¹' U
        rw [hUeq]
        exact Or.inl hk
      have hftend : Tendsto (fun k ↦ f (a k)) atTop (𝓝 (f z)) :=
        (f.continuous.tendsto z).comp htend
      have hftend' : Tendsto (fun k ↦ f (a k)) atTop (𝓝 (f origin)) := by
        simp [hfa]
      exact tendsto_nhds_unique hftend hftend'
    · exact hoff ⟨z.toBase.toPoint, hz⟩ ⟨basePt, basePt_notMem_seqPoint⟩
  exact (hconst x).trans (hconst y).symm

/-! ### Homeomorphism off the origin, countable metacompactness, and local connectedness -/

/-- Off `origin`, `Space` is homeomorphic to `Base \ {⟨basePt⟩}`, because `seqSet` is already
closed in `Base \ {⟨basePt⟩}`. -/
def complOriginHomeomorph :
    {x : Space // x ≠ origin} ≃ₜ {y : Base // y ≠ ⟨basePt⟩} where
  toFun x := ⟨x.val.toBase, fun h ↦ x.property (Space.ext h)⟩
  invFun y := ⟨⟨y.val⟩, fun h ↦ y.property (congrArg Space.toBase h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_toBase.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine continuous_induced_rng.mpr (continuous_def.mpr fun U hU ↦ ?_)
    obtain ⟨V, W, hV, hW, hUeq⟩ := isOpen_iff.mp hU
    rw [isOpen_induced_iff]
    refine ⟨V ∪ (W \ insert ⟨basePt⟩ seqSet),
      hV.union (hW.sdiff isClosed_insert_seqSet), ?_⟩
    ext ⟨y, hy⟩
    change y ∈ V ∪ (W \ insert ⟨basePt⟩ seqSet) ↔ y ∈ Space.mk ⁻¹' U
    rw [hUeq]
    simp only [mem_union, Set.mem_sdiff, mem_insert_iff, hy, false_or]

/-- `Space` is countably metacompact: the open complement of `{origin}` is homeomorphic to
`Base \ {⟨basePt⟩}` (countably metacompact) and its complement `{origin}` is finite. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Space := by
  let _ : T25Space Space := t25Space
  have hO : IsOpen ({origin}ᶜ : Set Space) := isOpen_compl_singleton
  have hcm : CountablyMetacompactSpace ({origin}ᶜ : Set Space) :=
    (Homeomorph.countablyMetacompactSpace_iff complOriginHomeomorph).mpr
      countablyMetacompactSpace_compl_basePt
  have hK : IsCountablyCompact ({origin}ᶜ : Set Space)ᶜ := by
    rw [compl_compl]
    exact isCompact_singleton.isCountablyCompact
  exact countablyMetacompactSpace_of_open_of_countablyCompact_compl hO hK

/-- For `0 < r < 1`, the open ball around `baseLevel` in `Level` minus `seqLevelSet` is
preconnected. -/
private theorem isPreconnected_ball_sdiff_seqLevelSet {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsPreconnected ({p : Level | dist (toPlane p) basePlane < r} \ seqLevelSet) := by
  let O : Set (ℝ × ℝ) := Metric.ball basePlane r
  have hO_open : IsOpen O := Metric.isOpen_ball
  have hO_conv : Convex ℝ O := convex_ball basePlane r
  have hbaseO : basePlane ∈ O := Metric.mem_ball_self hr0
  have hpre_plane : IsPreconnected ((BernsteinPlane.carrier ∩ O) \ range seqPlane) :=
    isPreconnected_carrier_inter_open_convex_sdiff_range hO_open hO_conv basePlane_mem_carrier
      tendsto_seqPlane seqPlane_ne_basePlane
  let Upper : Set Level := {p : Level | 0 < (toPlane p).2}
  have hball_pos : ∀ q ∈ O, 0 < q.2 := by
    intro q hq
    have hd2 : dist q.2 basePlane.2 < r :=
      (max_lt_iff.mp (by simpa [O, Metric.mem_ball, Prod.dist_eq] using hq)).2
    rw [Real.dist_eq, abs_lt] at hd2
    linarith [one_lt_basePlane_snd, hd2.1]
  let S_up : Set Upper := {p : Upper | dist (toPlane p.val) basePlane < r ∧ p.val ∉ seqLevelSet}
  have himg_eq : (fun p : Upper ↦ toPlane p.val) '' S_up =
      (BernsteinPlane.carrier ∩ O) \ range seqPlane := by
    ext q
    constructor
    · rintro ⟨p, ⟨hdist, hnot⟩, rfl⟩
      refine ⟨⟨?_, hdist⟩, ?_⟩
      · have hmem := p.val.property
        rcases hmem with h0 | hcar
        · exfalso
          have hpos : 0 < (toPlane p.val).2 := p.property
          have hzero : (toPlane p.val).2 = 0 := h0
          linarith
        · exact hcar
      · rintro ⟨n, hn⟩
        apply hnot
        refine ⟨n, BernsteinTPDCorkscrew.toPlane_injective ?_⟩
        rw [toPlane_seqLevel, hn]
    · rintro ⟨⟨hqcar, hqO⟩, hqnot⟩
      have hpos : 0 < q.2 := hball_pos q hqO
      let p : Level := ofCarrier hpos.le hqcar
      have hp_pos : p ∈ Upper := by
        change 0 < (toPlane p).2
        rw [BernsteinTPDCorkscrew.toPlane_ofCarrier]
        exact hpos
      refine ⟨⟨p, hp_pos⟩, ⟨?_, ?_⟩, BernsteinTPDCorkscrew.toPlane_ofCarrier hpos.le hqcar⟩
      · change dist (toPlane p) basePlane < r
        rw [BernsteinTPDCorkscrew.toPlane_ofCarrier]
        exact hqO
      · rintro ⟨n, hn⟩
        apply hqnot
        refine ⟨n, ?_⟩
        have h := congrArg toPlane hn
        rwa [toPlane_seqLevel, BernsteinTPDCorkscrew.toPlane_ofCarrier] at h
  have hS_up_pre : IsPreconnected S_up := by
    have hpre_img : IsPreconnected ((fun p : Upper ↦ toPlane p.val) '' S_up) := by
      rw [himg_eq]
      exact hpre_plane
    exact BernsteinTPDCorkscrew.isEmbedding_toPlane_upper.isInducing.isPreconnected_image.mp
      hpre_img
  have hval_img : Subtype.val '' S_up =
      {p : Level | dist (toPlane p) basePlane < r} \ seqLevelSet := by
    ext p
    constructor
    · rintro ⟨u, ⟨hd, hnot⟩, rfl⟩
      exact ⟨hd, hnot⟩
    · rintro ⟨hd, hnot⟩
      exact ⟨⟨p, hball_pos (toPlane p) hd⟩, ⟨hd, hnot⟩, rfl⟩
  rw [← hval_img]
  exact hS_up_pre.image Subtype.val continuous_subtype_val.continuousOn

/-- On `Base \ seqSet`, the inclusion `Space.mk : Base → Space` is continuous. -/
private theorem continuousOn_mk_compl_seqSet : ContinuousOn Space.mk seqSetᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_def.mpr fun U hU ↦ ?_
  obtain ⟨V, W, hV, hW, hUeq⟩ := isOpen_iff.mp hU
  rw [isOpen_induced_iff]
  refine ⟨V ∪ W, hV.union hW, ?_⟩
  ext ⟨y, hy⟩
  change y ∈ V ∪ W ↔ y ∈ Space.mk ⁻¹' U
  rw [hUeq]
  have hnot : y ∉ seqSet := hy
  simp only [mem_union, Set.mem_sdiff, hnot, not_false_eq_true, and_true]

private theorem exists_connected_nhds_origin {O : Set Space} (hO : IsOpen O)
    (hxO : origin ∈ O) : ∃ P ∈ 𝓝 origin, IsConnected P ∧ P ⊆ O := by
  let _ : LocallyConnectedSpace BernsteinTPDCorkscrew.Space :=
    BernsteinTPDCorkscrew.locallyConnectedSpace
  obtain ⟨V₁, V₂, hV₁, hV₂, hOeq⟩ := isOpen_iff.mp hO
  let W : Set Base := V₁ ∪ V₂
  have hW_open : IsOpen W := hV₁.union hV₂
  have hbase_W : (⟨basePt⟩ : Base) ∈ W := by
    have hmem : (⟨basePt⟩ : Base) ∈ V₁ ∪ (V₂ \ seqSet) := hOeq ▸ hxO
    rcases hmem with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hW_sub : W \ seqSet ⊆ Space.mk ⁻¹' O := by
    rintro y ⟨h1 | h2, hnot⟩
    · exact hOeq ▸ Or.inl h1
    · exact hOeq ▸ Or.inr ⟨h2, hnot⟩
  let φ : Level → Base := copy attachOffSeq 0 ∘ gluing.chart 0
  have hφ_cont : Continuous φ := (closedEmbedding_chart 0 0).continuous
  let Upper : Set Level := {p : Level | 0 < (toPlane p).2}
  have hbaseU : baseLevel ∈ Upper := by
    change 0 < (toPlane baseLevel).2
    rw [toPlane_baseLevel]
    linarith [one_lt_basePlane_snd]
  have hopen_sub : IsOpen ((Subtype.val : Upper → Level) ⁻¹' (φ ⁻¹' W)) :=
    (hW_open.preimage hφ_cont).preimage continuous_subtype_val
  rw [BernsteinTPDCorkscrew.isEmbedding_toPlane_upper.isInducing.isOpen_iff] at hopen_sub
  obtain ⟨G, hG_open, hG_eq⟩ := hopen_sub
  have hbaseG : basePlane ∈ G := by
    have hmem : (⟨baseLevel, hbaseU⟩ : Upper) ∈ (fun p : Upper ↦ toPlane p.val) ⁻¹' G :=
      hG_eq.symm ▸ (by simpa [φ, copy_chart_baseLevel] using hbase_W)
    simpa [toPlane_baseLevel] using hmem
  obtain ⟨r₀, hr₀, hr₀sub⟩ := Metric.isOpen_iff.mp hG_open basePlane hbaseG
  let r : ℝ := min (r₀ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hr_lt_one : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let B_lev : Set Level := {p : Level | dist (toPlane p) basePlane < r}
  have hB_open_lev : IsOpen B_lev :=
    isOpen_lt (BernsteinTPDCorkscrew.continuous_toPlane.dist continuous_const) continuous_const
  have hB_pos : ∀ p ∈ B_lev, 0 < (toPlane p).2 := by
    intro p hp
    have hd : dist (toPlane p).2 basePlane.2 < r :=
      (max_lt_iff.mp (by simpa [B_lev, Prod.dist_eq] using hp)).2
    rw [Real.dist_eq, abs_lt] at hd
    linarith [one_lt_basePlane_snd, hd.1]
  have hB_disjH : Disjoint B_lev gluing.H := by
    refine disjoint_left.mpr ?_
    rintro p hp ⟨x, -, hpx⟩
    have hpos := hB_pos p hp
    rw [← hpx, BernsteinTPDCorkscrew.toPlane_axis] at hpos
    exact lt_irrefl 0 hpos
  have hB_disjK : Disjoint B_lev gluing.K := by
    refine disjoint_left.mpr ?_
    rintro p hp ⟨x, -, hpx⟩
    have hpos := hB_pos p hp
    rw [← hpx, BernsteinTPDCorkscrew.toPlane_axis] at hpos
    exact lt_irrefl 0 hpos
  have hB_W : ∀ p ∈ B_lev, φ p ∈ W := fun p hp ↦
    (Set.ext_iff.mp hG_eq ⟨p, hB_pos p hp⟩).mp (hr₀sub (lt_trans hp hr_lt_r₀))
  let B_T : Set BernsteinTPDCorkscrew.Space := gluing.chart 0 '' B_lev
  have hBT_open : IsOpen B_T := gluing.isOpen_chart_image hB_open_lev hB_disjH hB_disjK 0
  let C : Set Base := connectedComponentIn (W \ seqSet) ⟨basePt⟩
  let A_r : Set Base := {y : Base | y ∈ seqSet ∧ dist (toPlane y.toPoint.coord) basePlane < r}
  let W₀ : Set Base := C ∪ A_r
  have hB_img_sub_C : φ '' (B_lev \ seqLevelSet) ⊆ C := by
    have hpre : IsPreconnected (φ '' (B_lev \ seqLevelSet)) :=
      (isPreconnected_ball_sdiff_seqLevelSet hr_pos hr_lt_one).image φ hφ_cont.continuousOn
    have hbase_mem : (⟨basePt⟩ : Base) ∈ φ '' (B_lev \ seqLevelSet) := by
      refine ⟨baseLevel, ⟨?_, fun h ↦ basePt_notMem_seqPoint ⟨rfl, rfl, h⟩⟩, copy_chart_baseLevel⟩
      change dist (toPlane baseLevel) basePlane < r
      rw [toPlane_baseLevel, dist_self]
      exact hr_pos
    have hsub_WS : φ '' (B_lev \ seqLevelSet) ⊆ W \ seqSet := by
      rintro _ ⟨q, ⟨hqB, hqnot⟩, rfl⟩
      exact ⟨hB_W q hqB, fun hqseq ↦ hqnot hqseq.2.2⟩
    exact hpre.subset_connectedComponentIn hbase_mem hsub_WS
  have hBT_sub : B_T ⊆ copy attachOffSeq 0 ⁻¹' W₀ := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hpseq : p ∈ seqLevelSet
    · refine Or.inr ⟨?_, hp⟩
      obtain ⟨n, rfl⟩ := hpseq
      exact copy_chart_seqLevel n
    · exact Or.inl (hB_img_sub_C ⟨p, ⟨hp, hpseq⟩, rfl⟩)
  have hW₀_open : IsOpen W₀ := by
    apply HewittBernsteinTPD.isOpen_iff.mpr
    intro i
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    by_cases hi : i = 0
    · subst hi
      by_cases hwB : w ∈ B_T
      · exact mem_of_superset (hBT_open.mem_nhds hwB) hBT_sub
      · have hwC : copy attachOffSeq 0 w ∈ C := by
          rcases hw with hc | ha
          · exact hc
          · exfalso
            apply hwB
            cases w with
            | neg => exact ((pairsOffSeq 0).2.property ha.1).elim
            | pos => exact ((pairsOffSeq 0).1.property ha.1).elim
            | point k p =>
              obtain ⟨-, hl, hseq⟩ := ha.1
              change k = 0 at hl
              subst hl
              refine ⟨p, ha.2, ?_⟩
              change gluing.chart 0 p = DoubleJones.Space.point 0 p
              simp only [DoubleJones.Data.chart, DoubleJones.Space.point.injEq, and_true]
              exact slot_of_pos_snd 0 (hB_pos p ha.2)
        have hw_WS : copy attachOffSeq 0 w ∈ W \ seqSet := connectedComponentIn_subset _ _ hwC
        let E_T : Set BernsteinTPDCorkscrew.Space :=
          gluing.chart 0 '' insert baseLevel seqLevelSet
        have hET_cl : IsClosed E_T :=
          (gluing.closedEmbedding_chart 0).isClosedMap _ isClosed_insert_seqLevelSet
        have hseq_sub_ET : copy attachOffSeq 0 ⁻¹' seqSet ⊆ E_T := by
          intro t ht
          cases t with
          | neg => exact ((pairsOffSeq 0).2.property ht).elim
          | pos => exact ((pairsOffSeq 0).1.property ht).elim
          | point k p =>
            obtain ⟨-, hl, n, hn⟩ := ht
            change k = 0 at hl
            subst hl
            refine ⟨seqLevel n, mem_insert_of_mem _ ⟨n, rfl⟩, ?_⟩
            change gluing.chart 0 (seqLevel n) = DoubleJones.Space.point 0 p
            simp only [DoubleJones.Data.chart, seqLevel_slot, DoubleJones.Space.point.injEq,
              true_and]
            exact hn
        have hw_notET : w ∉ E_T := by
          rintro ⟨p, rfl | ⟨n, rfl⟩, rfl⟩
          · apply hwB
            refine ⟨baseLevel, ?_, rfl⟩
            change dist (toPlane baseLevel) basePlane < r
            rw [toPlane_baseLevel, dist_self]
            exact hr_pos
          · exact hw_WS.2 (copy_chart_seqLevel n)
        have hopen_loc : IsOpen ((copy attachOffSeq 0 ⁻¹' W) \ E_T) :=
          (hW_open.preimage (continuous_copy 0)).sdiff hET_cl
        obtain ⟨V, ⟨hVo, hwV, hVc⟩, hVsub⟩ :=
          (LocallyConnectedSpace.open_connected_basis w).mem_iff.mp
            (hopen_loc.mem_nhds ⟨hw_WS.1, hw_notET⟩)
        refine mem_of_superset (hVo.mem_nhds hwV) fun z hz ↦ Or.inl ?_
        have himg_pre : IsPreconnected (copy attachOffSeq 0 '' V) :=
          hVc.isPreconnected.image (copy attachOffSeq 0) (continuous_copy 0).continuousOn
        have himg_sub : copy attachOffSeq 0 '' V ⊆ W \ seqSet := by
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨(hVsub hu).1, fun huseq ↦ (hVsub hu).2 (hseq_sub_ET huseq)⟩
        have hcomp_eq : connectedComponentIn (W \ seqSet) (copy attachOffSeq 0 w) = C :=
          (connectedComponentIn_eq hwC).symm
        rw [← hcomp_eq]
        exact himg_pre.subset_connectedComponentIn ⟨w, hwV, rfl⟩ himg_sub ⟨z, hz, rfl⟩
    · have hwC : copy attachOffSeq i w ∈ C := by
        rcases hw with hc | ha
        · exact hc
        · exact (copy_avoid_seqSet hi w ha.1).elim
      have hwW : copy attachOffSeq i w ∈ W := (connectedComponentIn_subset _ _ hwC).1
      obtain ⟨V, ⟨hVo, hwV, hVc⟩, hVW⟩ :=
        (LocallyConnectedSpace.open_connected_basis w).mem_iff.mp
          ((hW_open.preimage (continuous_copy i)).mem_nhds hwW)
      refine mem_of_superset (hVo.mem_nhds hwV) fun z hz ↦ Or.inl ?_
      have himg_pre : IsPreconnected (copy attachOffSeq i '' V) :=
        hVc.isPreconnected.image (copy attachOffSeq i) (continuous_copy i).continuousOn
      have himg_sub : copy attachOffSeq i '' V ⊆ W \ seqSet := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨hVW hu, copy_avoid_seqSet hi u⟩
      have hcomp_eq : connectedComponentIn (W \ seqSet) (copy attachOffSeq i w) = C :=
        (connectedComponentIn_eq hwC).symm
      rw [← hcomp_eq]
      exact himg_pre.subset_connectedComponentIn ⟨w, hwV, rfl⟩ himg_sub ⟨z, hz, rfl⟩
  have hC_sub_WS : C ⊆ W \ seqSet := connectedComponentIn_subset _ _
  have hW₀_diff : W₀ \ seqSet = C := by
    ext y
    constructor
    · rintro ⟨hc | ha, hnot⟩
      · exact hc
      · exact (hnot ha.1).elim
    · intro hc
      exact ⟨Or.inl hc, (hC_sub_WS hc).2⟩
  have hC_open : IsOpen (Space.mk '' C) := by
    refine ⟨∅, W₀, isOpen_empty, hW₀_open, ?_⟩
    ext y
    simp [hW₀_diff]
  have horigin_C : origin ∈ Space.mk '' C :=
    ⟨⟨basePt⟩, mem_connectedComponentIn ⟨hbase_W, basePt_notMem_seqSet⟩, rfl⟩
  have hC_conn : IsConnected (Space.mk '' C) := by
    refine ⟨⟨origin, horigin_C⟩, ?_⟩
    exact isPreconnected_connectedComponentIn.image Space.mk
      (continuousOn_mk_compl_seqSet.mono fun y hy ↦ (hC_sub_WS hy).2)
  refine ⟨Space.mk '' C, hC_open.mem_nhds horigin_C, hC_conn, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hW_sub (hC_sub_WS hy)

/-- `Space` is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace Space := by
  let _ : T25Space Space := t25Space
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  by_cases hx0 : x ≠ origin
  · let _ : LocallyConnectedSpace {z : Base // z ≠ ⟨basePt⟩} :=
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal.locallyConnectedSpace
    let _ : LocallyConnectedSpace {z : Space // z ≠ origin} :=
      complOriginHomeomorph.isOpenEmbedding.locallyConnectedSpace
    let x' : {z : Space // z ≠ origin} := ⟨x, hx0⟩
    have hO' : Subtype.val ⁻¹' O ∈ 𝓝 x' :=
      (hO.preimage continuous_subtype_val).mem_nhds hxO
    obtain ⟨V, ⟨hVo, hx'V, hVc⟩, hVO⟩ :=
      (LocallyConnectedSpace.open_connected_basis x').mem_iff.mp hO'
    have hval_open : IsOpenEmbedding (Subtype.val : {z : Space // z ≠ origin} → Space) :=
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
    refine ⟨Subtype.val '' V, (hval_open.isOpenMap _ hVo).mem_nhds ⟨x', hx'V, rfl⟩,
      hVc.isPreconnected.image Subtype.val continuous_subtype_val.continuousOn, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hOU (hVO hz)
  · push Not at hx0
    subst hx0
    obtain ⟨P, hPnhds, hPc, hPO⟩ := exists_connected_nhds_origin hO hxO
    exact ⟨P, hPnhds, hPc.isPreconnected, hPO.trans hOU⟩

end TopologyByExample.KModifiedHewittBernsteinTPD
