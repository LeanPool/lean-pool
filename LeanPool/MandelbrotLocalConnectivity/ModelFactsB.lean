/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ModelFactsA
public import LeanPool.MandelbrotLocalConnectivity.KahnTreeB
public import LeanPool.MandelbrotLocalConnectivity.KahnTreeA3

/-!
# The structure of a superattracting quadratic polynomial, II: no wandering or rotation domains

`f_a^p(0) = 0`. `to_basin`: every interior point of the filled Julia set is mapped by an iterate
into the immediate basin. Proof without the classification of Fatou components: otherwise the
`ω`-limit set `ω` of the
point lies off the basin. If `ω` meets the Julia set, the iterates, which are equicontinuous near
the point, contradict the expansion there. If not, `ω` has a positive distance from the Julia set,
every `c ∈ ω`
has preimages of all orders in `ω`, and these tend to the Julia set (`KahnTreeB.shrink`, applied
to a path from the Julia set to `c`).
`attr` is the field `attr` of `Prim.Model`. `small`: components of preimages of small disks off
the immediate basin are small. No hypothesis but `Ident.RiemannMapping`.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open MLC.Thurston (z)

namespace MLC.MFacts
open MLC.Prim MLC.CoverFacts MLC.Centers MLC.Delay MLC.FinOrb

variable {a : ℂ} {p : ℕ} {V W : Set ℂ}

/-- the immediate basin of the critical cycle -/
noncomputable def Bas (a : ℂ) : Set ℂ := ⋃ i, Prim.U a i

lemma fill_it {w : ℂ} (n : ℕ) : (f a)^[n] w ∈ fill a ↔ w ∈ fill a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', Prim.fill_iff, ih]

lemma bd_iff {w : ℂ} : w ∈ frontier (fill a) ↔ w ∈ fill a ∧ w ∉ interior (fill a) := by
  rw [(fill_cpt a).isClosed.frontier_eq]; rfl

lemma bd_it {w : ℂ} (n : ℕ) : (f a)^[n] w ∈ frontier (fill a) ↔ w ∈ frontier (fill a) := by
  rw [bd_iff, bd_iff, fill_it, int_iter]

lemma it_diff (a : ℂ) (n : ℕ) : Differentiable ℂ (f a)^[n] := iter_diff a n

/--
a set that is mapped into a small disk is small, if the derivatives over the center are large
-/
lemma small {x : ℂ} {R : ℝ} (hR : 0 < R) (hx : ∀ j, 1 ≤ j → (f a)^[j] 0 ∉ ball x R)
    (E : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ y, (f a)^[n] y = x → ‖deriv (f a)^[n] y‖⁻¹ < δ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      ∀ S : Set ℂ,
        IsPreconnected S →
          MapsTo (f a)^[n] S (ball x (R / 2)) → ∀ u ∈ S, ∀ v ∈ S, dist u v < δ :=
  by
  filter_upwards [E (δ / (64 * R)) (by positivity)] with n hn S hS hSm u hu v hv
  have hb : ball x (R / 2) ⊆ ball x R := ball_subset_ball (by linarith)
  obtain ⟨G, g1, g2, g3⟩ :=
    Quad.NT.exists_inverse_branch a hR n u (fun j h _ => hx j h) (hb (hSm hu))
  have hB : KahnTreeB.Br a n x R (G x) G := ⟨g1, g2, rfl⟩
  have e : EqOn (fun w => w) (fun w => G ((f a)^[n] w)) S :=
    by
    refine
      Surf.lift_unique ((AlignM.double_f a).cov_iter n) hS continuousOn_id
        (g1.continuousOn.comp (it_diff a n).continuous.continuousOn fun w hw => hb (hSm hw))
        (fun w hw => (g2 _ (hb (hSm hw))).symm) (fun w hw h => ?_) hu g3.symm
    obtain ⟨k, -, hk⟩ := h
    exact
      hx (k + 1) (by omega)
        (by rw [show (f a)^[k + 1] 0 = (f a)^[n] w from hk]; exact hb (hSm hw))
  have h1 := hB.deriv (mem_ball_self hR)
  have h2 : ‖deriv G x‖ < δ / (64 * R) := by
    rw [eq_inv_of_mul_eq_one_left h1, norm_inv]; exact hn _ (g2 x (mem_ball_self hR))
  have dd : ∀ w ∈ closedBall x (R / 2), ‖deriv G w‖ ≤ 64 * ‖deriv G x‖ := fun w hw =>
    by
    have h2 :=
      (Chart.Koebe.dist _root_.MLC.koebe hR g1 hB.inj (ρ := 1 / 2) (by norm_num) (w := w)
          (by rw [mem_closedBall_iff_norm] at hw; linarith)).1
    norm_num at h2; exact h2
  have hcb : closedBall x (R / 2) ⊆ ball x R := closedBall_subset_ball (by linarith)
  have h3 :=
    (convex_closedBall x (R / 2)).norm_image_sub_le_of_norm_deriv_le (f := G)
      (fun w hw => g1.differentiableAt (isOpen_ball.mem_nhds (hcb hw))) dd
      (ball_subset_closedBall (hSm hv)) (ball_subset_closedBall (hSm hu))
  have eu : u = G ((f a)^[n] u) := e hu
  have ev : v = G ((f a)^[n] v) := e hv
  rw [dist_eq_norm, eu, ev]
  rw [← dist_eq_norm ((f a)^[n] u)] at h3
  have h4 : dist ((f a)^[n] u) ((f a)^[n] v) ≤ R :=
    by
    have := dist_triangle_right ((f a)^[n] u) ((f a)^[n] v) x
    have a1 := mem_ball.1 (hSm hu)
    have a2 := mem_ball.1 (hSm hv)
    linarith
  have h5 : 64 * ‖deriv G x‖ * dist ((f a)^[n] u) ((f a)^[n] v) ≤ 64 * ‖deriv G x‖ * R := by
    gcongr
  have h6 : 64 * ‖deriv G x‖ * R < δ := by rw [lt_div_iff₀ (by positivity)] at h2; linarith
  rw [← eu, ← ev] at h3 ⊢
  linarith

section Super
variable (hp : 0 < p) (h0 : z a p = 0)
include hp h0

lemma orb_fin : (range fun j => (f a)^[j] 0).Finite :=
  by
  refine ((Finset.range p).image fun j => z a j).finite_toSet.subset ?_
  rintro _ ⟨j, rfl⟩
  exact
    Finset.mem_coe.2
      (Finset.mem_image.2 ⟨j % p, Finset.mem_range.2 (Nat.mod_lt _ hp), z_mod h0 j⟩)

lemma bas_open : IsOpen (Bas a) := isOpen_iUnion fun i => (U_comp hp h0 i).isOpen

lemma bas_it {w : ℂ} (h : w ∈ Bas a) (n : ℕ) : (f a)^[n] w ∈ Bas a := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨i + n, by rw [← U_steps hp h0]; exact mem_image_of_mem _ hi⟩

lemma orb_bas (j : ℕ) : (f a)^[j] 0 ∈ Bas a := mem_iUnion.2 ⟨j, z_mem_U hp h0 j⟩

lemma bas_int : Bas a ⊆ interior (fill a) := iUnion_subset fun i => (U_comp hp h0 i).sub_int

/-- a point off the basin has a disk without points of the critical orbit -/
lemma exists_disk {x : ℂ} (hx : x ∉ Bas a) : ∃ R > 0, ∀ j, 1 ≤ j → (f a)^[j] 0 ∉ ball x R :=
  by
  have h1 : (range fun j => (f a)^[j] 0)ᶜ ∈ 𝓝 x :=
    (orb_fin hp h0).isClosed.isOpen_compl.mem_nhds
      (by rintro ⟨j, hj⟩; exact hx (hj ▸ orb_bas hp h0 j))
  obtain ⟨R, hR, h2⟩ := Metric.mem_nhds_iff.1 h1
  exact ⟨R, hR, fun j _ hj => h2 hj ⟨j, rfl⟩⟩

/-- **Every interior point of the filled Julia set is mapped into the immediate basin.** -/
theorem to_basin {w : ℂ} (hw : w ∈ interior (fill a)) : ∃ n, (f a)^[n] w ∈ Bas a :=
  by
  by_contra! hcon
  have hK := fill_cpt a
  have hwK : ∀ n, (f a)^[n] w ∈ fill a := fun n => (fill_it n).2 (interior_subset hw)
  set ω : Set ℂ := {c | MapClusterPt c atTop fun n => (f a)^[n] w} with hω
  have ωK : ω ⊆ fill a := fun c hc =>
    hK.isClosed.mem_of_frequently_of_tendsto (b := 𝓝 c ⊓ map (fun n => (f a)^[n] w) atTop)
      (f := fun x => x)
      (by
        have : (𝓝 c ⊓ map (fun n => (f a)^[n] w) atTop).NeBot := hc
        refine Eventually.frequently ?_
        exact
          (Eventually.filter_mono inf_le_right
            (eventually_map.2 (Eventually.of_forall hwK))))
      (tendsto_id.mono_left inf_le_left)
  have ωB : ∀ c ∈ ω, c ∉ Bas a := fun c hc h =>
    by
    obtain ⟨n, hn⟩ :=
      (mapClusterPt_iff_frequently.1 hc _ ((bas_open hp h0).mem_nhds h)).exists
    exact hcon n hn
  have ωsub :
    ∀ c ∈ ω, ∃ ν : ℕ → ℕ, StrictMono ν ∧ Tendsto (fun k => (f a)^[ν k] w) atTop (𝓝 c) :=
    fun c hc => MapClusterPt.tendsto_subseq hc
  have ωmem :
    ∀ (ν : ℕ → ℕ) (c : ℂ),
      Tendsto ν atTop atTop → Tendsto (fun k => (f a)^[ν k] w) atTop (𝓝 c) → c ∈ ω :=
    fun ν c h1 h2 => MapClusterPt.of_comp h1 h2.mapClusterPt
  have ωback : ∀ c ∈ ω, ∀ l, ∃ c' ∈ ω, (f a)^[l] c' = c := fun c hc l =>
    by
    obtain ⟨ν, h1, h2⟩ := ωsub c hc
    obtain ⟨c', -, μ, h3, h4⟩ := hK.tendsto_subseq fun k => hwK (ν k - l)
    have h5 : Tendsto (fun k => ν (μ k)) atTop atTop :=
      h1.tendsto_atTop.comp h3.tendsto_atTop
    refine ⟨c', ωmem (fun k => ν (μ k) - l) c' ((tendsto_sub_atTop_nat l).comp h5) h4, ?_⟩
    refine
      tendsto_nhds_unique (((it_diff a l).continuous.tendsto c').comp h4)
        ((h2.comp h3.tendsto_atTop).congr' ?_)
    filter_upwards [h5.eventually_ge_atTop l] with k hk
    simp only [comp_apply]
    rw [← iterate_add_apply, Nat.add_sub_cancel' hk]
  obtain ⟨c, -, hc⟩ :=
    hK.exists_mapClusterPt (f := atTop) (u := fun n => (f a)^[n] w)
      (Filter.tendsto_principal.2 (Eventually.of_forall hwK))
  have hc : c ∈ ω := hc
  by_cases hJ : ∃ x ∈ ω, x ∈ frontier (fill a)
  · -- a limit point on the Julia set
    obtain ⟨x, hx, hxJ⟩ := hJ
    obtain ⟨R, hR, hR'⟩ := exists_disk hp h0 (ωB x hx)
    obtain ⟨ν, h1, h2⟩ := ωsub x hx
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hw)
    obtain ⟨B, hB, hB'⟩ := hK.isBounded.exists_pos_norm_le
    have hd :
      ∀ n, ∀ u ∈ ball w r, dist ((f a)^[n] u) ((f a)^[n] w) ≤ (2 * B + 1) / r * dist u w :=
      fun n u hu =>
      by
      refine
        Complex.dist_le_div_mul_dist_of_mapsTo_ball (it_diff a n).differentiableOn
          (fun v hv => ?_) hu
      rw [mem_closedBall_iff_norm]
      have a1 := hB' _ ((fill_it n).2 (hr' hv))
      have a2 := hB' _ (hwK n)
      linarith [norm_sub_le ((f a)^[n] v) ((f a)^[n] w)]
    set s := min (r / 2) (R * r / (4 * (2 * B + 1))) with hs
    have hs0 : 0 < s := by positivity
    have hsr : s < r := (min_le_left _ _).trans_lt (by linarith)
    have hE :
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ y, (f a)^[n] y = x → ‖deriv (f a)^[n] y‖⁻¹ < δ :=
      fun δ hδ => by
      filter_upwards [KahnTreeB.expand hK hR hR' hδ] with n hn y hy using
        hn y ((bd_it n).1 (by rw [hy]; exact hxJ)) hy
    have h3 := h1.tendsto_atTop.eventually (small hR hR' hE (half_pos hs0))
    obtain ⟨k, k1, k2⟩ :=
      (h3.and (h2.eventually (ball_mem_nhds x (show 0 < R / 4 by positivity)))).exists
    have h4 : MapsTo (f a)^[ν k] (ball w s) (ball x (R / 2)) := fun u hu =>
      by
      have b1 := hd (ν k) u (ball_subset_ball hsr.le hu)
      have b2 :
        (2 * B + 1) / r * dist u w ≤ (2 * B + 1) / r * (R * r / (4 * (2 * B + 1))) := by
        gcongr; exact (mem_ball.1 hu).le.trans (min_le_right _ _)
      have b3 : (2 * B + 1) / r * (R * r / (4 * (2 * B + 1))) = R / 4 := by field_simp
      rw [mem_ball]
      have := dist_triangle ((f a)^[ν k] u) ((f a)^[ν k] w) x
      have b4 : dist ((f a)^[ν k] w) x < R / 4 := k2
      linarith
    have h5 : w + (s / 2 : ℝ) ∈ ball w s := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real,
        Real.norm_of_nonneg (by positivity)];
      linarith
    have h6 := k1 _ (convex_ball w s).isPreconnected h4 _ h5 _ (mem_ball_self hs0)
    rw [dist_eq_norm, add_sub_cancel_left, norm_real,
      Real.norm_of_nonneg (by positivity)] at h6
    exact lt_irrefl _ h6
  · -- all limit points in the interior
    push Not at hJ
    have ωc : IsCompact ω := hK.of_isClosed_subset isClosed_setOfPred_clusterPt ωK
    obtain ⟨ε, hε, hdis⟩ := (disjoint_left.2 hJ).exists_thickenings ωc isClosed_frontier
    have hci : c ∈ interior (fill a) := by
      by_contra h; exact
        hJ c hc
          (bd_iff.2 ⟨ωK hc, h⟩)
            -- the first point of the horizontal ray from `c` off the interior
    obtain ⟨B, hB, hB'⟩ := hK.isBounded.exists_pos_norm_le
    set T : Set ℝ := {t | 0 ≤ t ∧ c + (t : ℂ) ∉ interior (fill a)} with hT
    have hTne : T.Nonempty :=
      ⟨B + ‖c‖ + 1, by positivity, fun h =>
        by
        have h1 := hB' _ (interior_subset h)
        have h2 : ((B + ‖c‖ + 1 : ℝ) : ℂ) = (c + ((B + ‖c‖ + 1 : ℝ) : ℂ)) - c := by ring
        have h3 := norm_sub_le (c + ((B + ‖c‖ + 1 : ℝ) : ℂ)) c
        rw [← h2, norm_real, Real.norm_of_nonneg (by positivity)] at h3
        linarith⟩
    have hTc : IsClosed T :=
      (isClosed_Ici (a := (0 : ℝ))).inter
        (isOpen_interior.isClosed_compl.preimage
          (by fun_prop : Continuous fun t : ℝ => c + (t : ℂ)))
    have hTb : BddBelow T := ⟨0, fun t ht => ht.1⟩
    set b := sInf T with hb
    obtain ⟨hb0, hbn⟩ : b ∈ T := hTc.csInf_mem hTne hTb
    have hbi : ∀ t, 0 ≤ t → t < b → c + (t : ℂ) ∈ interior (fill a) := fun t h1 h2 => by
      by_contra h; exact absurd (csInf_le hTb ⟨h1, h⟩) (not_le.2 h2)
    have hbpos : 0 < b := lt_of_le_of_ne hb0 fun h => hbn (by rw [← h]; simpa using hci)
    set y := c + (b : ℂ) with hy
    have hyK : y ∈ fill a :=
      by
      refine
        hK.isClosed.mem_of_frequently_of_tendsto (b := 𝓝[<] b) (f := fun t : ℝ =>
          c + (t : ℂ)) ?_
          ((by fun_prop : Continuous fun t : ℝ => c + (t : ℂ)).continuousAt.mono_left
            nhdsWithin_le_nhds)
      refine Eventually.frequently ?_
      filter_upwards [Ioo_mem_nhdsLT hbpos] with t ht using
        interior_subset (hbi t ht.1.le ht.2)
    have hyJ : y ∈ frontier (fill a) := bd_iff.2 ⟨hyK, hbn⟩
    have hV : Prim.Comp (fill a) (connectedComponentIn (interior (fill a)) c) :=
      ⟨c, hci, rfl⟩
    have hcV := mem_connectedComponentIn hci
    set V := connectedComponentIn (interior (fill a)) c
    have hbV : ∀ t, 0 ≤ t → t < b → c + (t : ℂ) ∈ V := fun t h1 h2 =>
      by
      have h3 : (fun t : ℝ => c + (t : ℂ)) '' Ico 0 b ⊆ V :=
        hV.absorb (isPreconnected_Ico.image _ (by fun_prop))
          (by rintro _ ⟨s, hs, rfl⟩; exact hbi s hs.1 hs.2)
          ⟨c, ⟨0, ⟨le_rfl, hbpos⟩, by simp⟩, hcV⟩
      exact h3 ⟨t, ⟨h1, h2⟩, rfl⟩
    set ρ : ℝ → ℂ := fun t => c + ((b - t : ℝ) : ℂ) with hρ
    have hρc : Continuous ρ := by fun_prop
    have hρ0 : ∀ t ∈ Icc 0 b, ∀ j, ρ t ≠ (f a)^[j] 0 := fun t ht j h =>
      by
      rcases ht.1.eq_or_lt with rfl | h1
      · refine hbn (bas_int hp h0 ?_)
        have : ρ 0 = y := by simp [hρ, hy]
        rw [← this, h]; exact orb_bas hp h0 j
      · have h2 : z a j ∈ V := by
          have : z a j = ρ t := h.symm
          rw [this]; exact hbV _ (by linarith [ht.2]) (by linarith)
        refine ωB c hc (mem_iUnion.2 ⟨j, ?_⟩)
        rw [← hV.eq_of (U_comp hp h0 j) ⟨_, h2, z_mem_U hp h0 j⟩]; exact hcV
    obtain ⟨n, hn⟩ :=
      (KahnTreeB.shrink hK (orb_fin hp h0) hb0 hρc.continuousOn hρ0 hε).exists
    obtain ⟨c', hc', e'⟩ := ωback c hc n
    have hcl : ∀ t : ℝ, max 0 (min b t) ∈ Icc 0 b := fun t =>
      ⟨le_max_left _ _, max_le hb0 (min_le_left _ _)⟩
    have hcl' : ∀ t ∈ Icc 0 b, max 0 (min b t) = t := fun t ht => by
      rw [min_eq_right ht.2, max_eq_right ht.1]
    obtain ⟨τ, t1, t2, t3⟩ :=
      Surf.exists_lift ((AlignM.double_f a).cov_iter n) (convex_univ (𝕜 := ℝ) (E := ℝ))
        isOpen_univ (f := fun t => ρ (max 0 (min b t)))
        (hρc.comp (by fun_prop)).continuousOn
        (fun t _ => by rintro ⟨k, -, h⟩; exact hρ0 _ (hcl t) (k + 1) h.symm) (mem_univ b)
        (e := c') (by rw [e', hcl' b ⟨hb0, le_rfl⟩]; simp [hρ])
    have t4 : ∀ t ∈ Icc 0 b, (f a)^[n] (τ t) = ρ t := fun t ht => by
      rw [t3 t (mem_univ _), hcl' t ht]
    have hτ0 : τ 0 ∈ frontier (fill a) :=
      (bd_it n).1 (by rw [t4 0 ⟨le_rfl, hb0⟩]; simpa [hρ] using hyJ)
    have h7 := hn τ (t1.mono (subset_univ _)) t4 hτ0 b ⟨hb0, le_rfl⟩
    rw [t2] at h7
    exact
      disjoint_left.1 hdis (self_subset_thickening hε _ hc')
        (mem_thickening_iff.2 ⟨τ 0, hτ0, h7⟩)

/-- **The field `attr`**: every interior point is attracted by the critical cycle. -/
theorem attr (hRM : Ident.RiemannMapping) {w : ℂ} (hw : w ∈ interior (fill a)) :
    ∃ i, Tendsto (fun n => (f a)^[n * p] w) atTop (𝓝 (z a i)) :=
  by
  obtain ⟨n, hn⟩ := to_basin hp h0 hw
  have h1 : (f a)^[n * p] w ∈ Bas a :=
    by
    have : n * p = (n * p - n) + n := by have := Nat.le_mul_of_pos_right n hp; omega
    rw [this, iterate_add_apply]; exact bas_it hp h0 hn _
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  rw [U_eq] at hi
  have h2 := KahnTree.cp_attr hRM hp (z_fix h0 i) (der0 hp h0 i) hi
  refine ⟨i, (tendsto_add_atTop_iff_nat n).1 (h2.congr fun k => ?_)⟩
  rw [← iterate_add_apply]; congr 1; ring

/-- every component is mapped onto a component of the immediate basin -/
lemma comp_level (hV : Prim.Comp (fill a) V) : ∃ m i, (f a)^[m] '' V = Prim.U a i := by
  obtain ⟨w, hw⟩ := hV.nonempty
  obtain ⟨n, hn⟩ := to_basin hp h0 (hV.sub_int hw)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hn
  exact ⟨n, i, (comp_iter hV n).eq_of (U_comp hp h0 i) ⟨_, mem_image_of_mem _ hw, hi⟩⟩

/-- **Expansion off the immediate basin** -/
theorem expand_all {x : ℂ} (hxK : x ∈ fill a) (hxB : x ∉ Bas a) {R : ℝ} (hR : 0 < R)
    (hx : ∀ j, 1 ≤ j → (f a)^[j] 0 ∉ ball x R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ y, (f a)^[n] y = x → ‖deriv (f a)^[n] y‖⁻¹ < δ :=
  by
  have hc := fill_cpt a
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ν, hν, h1⟩ := extraction_of_frequently_atTop hcon
  push Not at h1
  choose y y2 y3 using h1
  have y1 : ∀ k, y k ∈ fill a := fun k => (fill_it (ν k)).1 (by rw [y2 k]; exact hxK)
  obtain ⟨y₀, hy₀, ψ, hψ, hlim⟩ := hc.tendsto_subseq y1
  have key : ∀ k, ball (y k) (R * δ / 4) ⊆ (f a)^[ν k] ⁻¹' ball x R := fun k =>
    by
    obtain ⟨G, hG⟩ := KahnTreeB.br_exists hR hx (y2 k)
    have h2 := hG.deriv (mem_ball_self hR)
    rw [hG.val] at h2
    have h3 : ‖deriv G x‖ = ‖deriv (f a)^[ν k] (y k)‖⁻¹ := by
      rw [eq_inv_of_mul_eq_one_left h2, norm_inv]
    have h4 := Chart.Koebe.quarter _root_.MLC.koebe hR hG.diff hG.inj
    rw [hG.val, h3] at h4
    intro w hw
    obtain ⟨v, hv, rfl⟩ := h4 (ball_subset_ball (by have := y3 k; gcongr) hw)
    rw [mem_preimage, hG.right v hv]; exact hv
  have h2 : ball y₀ (R * δ / 8) ⊆ fill a := fun w hw =>
    by
    refine KahnTreeB.fill_of_freq (x := x) (R := R) ?_
    have h3 : ∀ᶠ k in atTop, (f a)^[ν (ψ k)] w ∈ ball x R :=
      by
      filter_upwards [hlim.eventually
          (ball_mem_nhds y₀ (show 0 < R * δ / 8 by positivity))] with
        k hk
      refine key _ ?_
      rw [mem_ball] at hw ⊢
      have h5 : dist (y (ψ k)) y₀ < R * δ / 8 := hk
      calc
        dist w (y (ψ k)) ≤ dist w y₀ + dist y₀ (y (ψ k)) := dist_triangle _ _ _
        _ < R * δ / 4 := by rw [dist_comm y₀]; linarith
    exact (hν.comp hψ).tendsto_atTop.frequently h3.frequently
  obtain ⟨n, hn⟩ :=
    to_basin hp h0 (mem_interior.2 ⟨_, h2, isOpen_ball, mem_ball_self (by positivity)⟩)
  have h3 : ∀ᶠ k in atTop, (f a)^[n] (y (ψ k)) ∈ Bas a :=
    (((it_diff a n).continuous.tendsto y₀).comp hlim).eventually
      ((bas_open hp h0).mem_nhds hn)
  obtain ⟨k, k1, k2⟩ := (h3.and ((hν.comp hψ).tendsto_atTop.eventually_ge_atTop n)).exists
  have k2 : n ≤ ν (ψ k) := k2
  have := bas_it hp h0 k1 (ν (ψ k) - n)
  rw [← iterate_add_apply, Nat.sub_add_cancel k2, y2] at this
  exact hxB this

/-- **The field `rep`** (Fatou): the other cycles repel. -/
theorem rep {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : (f a)^[n] w = w) :
    (∃ i, w = z a i) ∨ 1 < ‖deriv (f a)^[n] w‖ :=
  by
  by_cases h : ∃ i, w = z a i
  · exact Or.inl h
  · push Not at h
    refine Or.inr (AMap.repelling (w := 0) hp hn h0 ?_ hw fun i hi => h i hi.symm)
    exact der0 hp h0 0

end Super
end MLC.MFacts
