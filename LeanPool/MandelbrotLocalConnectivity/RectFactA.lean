/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Convex.GaugeRescale
public import LeanPool.MandelbrotLocalConnectivity.AnnulD

/-!
# Rectangles between homotopic arcs, part A: the plane

A covering `p` of a surface by the plane, and a disk `g '' ball 0 1` in the plane bounded by a
Jordan curve on which `p` is injective.

* `clopen_sub`: a connected set that misses the image of the curve and meets the image of the disk
  lies in the image of the disk.
* `no_lift`: if the image of the disk does not contain the starting point of an arc of the curve,
  the disk contains no point over this arc.
* `inj_disk`: if the disk contains no point over the curve, `p` is injective on the closed disk.
* `fill`: a square is mapped onto the closed disk with prescribed boundary values (Schoenflies and
  Alexander's trick).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.RectF

/-! ## 1. Coverings and disks -/

instance : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
instance : LocallyPathConnectedSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

section disk
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {p : ℂ → Y} {g : ℂ ≃ₜ ℂ}

lemma disk_union (g : ℂ ≃ₜ ℂ) {x : ℂ} (hx : x ∈ g '' closedBall 0 1) :
    x ∈ g '' ball 0 1 ∨ x ∈ g '' sphere 0 1 := by
  rwa [← ball_union_sphere, image_union] at hx

lemma disk_disj (g : ℂ ≃ₜ ℂ) {x : ℂ} (hx : x ∈ g '' ball 0 1) (hx' : x ∈ g '' sphere 0 1) :
    False := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨y', hy', h⟩ := hx'
  rw [g.injective h] at hy'
  exact absurd (mem_sphere.1 hy') (mem_ball.1 hy).ne

lemma disk_compact (g : ℂ ≃ₜ ℂ) : IsCompact (g '' closedBall 0 1) :=
  (isCompact_closedBall _ _).image g.continuous
lemma disk_open (g : ℂ ≃ₜ ℂ) : IsOpen (g '' ball 0 1) := g.isOpenMap _ isOpen_ball
lemma disk_sub (g : ℂ ≃ₜ ℂ) : g '' ball 0 1 ⊆ g '' closedBall 0 1 :=
  image_mono ball_subset_closedBall
lemma disk_closure (g : ℂ ≃ₜ ℂ) : closure (g '' ball 0 1) = g '' closedBall 0 1 := by
  rw [← g.image_closure, closure_ball _ one_ne_zero]

lemma clopen_sub (hp : IsLocalHomeomorph p) {A : Set Y} (hA : IsPreconnected A)
    (hd : ∀ x ∈ g '' sphere 0 1, p x ∉ A) (hne : ∃ x ∈ g '' ball 0 1, p x ∈ A) :
    A ⊆ p '' (g '' ball 0 1) := by
  obtain ⟨x, hx, hxA⟩ := hne
  refine
    hA.subset_of_closure_inter_subset (hp.isOpenMap _ (disk_open g))
      ⟨p x, hxA, mem_image_of_mem _ hx⟩ ?_
  rintro y ⟨hy, hyA⟩
  have h1 : IsClosed (p '' (g '' closedBall 0 1)) :=
    ((disk_compact g).image hp.continuous).isClosed
  obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono (disk_sub g)) h1 hy
  rcases disk_union g hz with h | h
  · exact mem_image_of_mem _ h
  · exact absurd hyA (hd z h)

/-- the double points form a closed set -/
lemma isClosed_dbl (hp : IsLocalHomeomorph p) :
    IsClosed {z : ℂ × ℂ | p z.1 = p z.2 ∧ z.1 ≠ z.2} :=
  by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, x'⟩ hx
  by_cases h : p x = p x'
  · obtain rfl : x = x' := by by_contra h'; exact hx ⟨h, h'⟩
    obtain ⟨U, hU, hxU, hi⟩ := hp.isLocallyInjective x
    filter_upwards [prod_mem_nhds (hU.mem_nhds hxU) (hU.mem_nhds hxU)] with z hz hz'
    exact hz'.2 (hi hz.1 hz.2 hz'.1)
  · have h1 : IsOpen {z : ℂ × ℂ | p z.1 ≠ p z.2} :=
      isOpen_ne_fun (hp.continuous.comp continuous_fst) (hp.continuous.comp continuous_snd)
    filter_upwards [h1.mem_nhds h] with z hz hz' using hz hz'.1

theorem inj_disk (hp : IsLocalHomeomorph p) (hJ : InjOn p (g '' sphere 0 1))
    (hd : ∀ x ∈ g '' ball 0 1, ∀ y ∈ g '' sphere 0 1, p x ≠ p y) :
    InjOn p (g '' closedBall 0 1) :=
  by
  set D := g '' ball 0 1 with hD
  let N : Set ℂ := {x | x ∈ D ∧ ∃ x' ∈ D, x' ≠ x ∧ p x' = p x}
  have hcl : ∀ x ∈ closure N, ∃ x' ∈ g '' closedBall 0 1, x' ≠ x ∧ p x' = p x :=
    by
    let P : Set (ℂ × ℂ) :=
      ((g '' closedBall 0 1) ×ˢ (g '' closedBall 0 1)) ∩ {z | p z.1 = p z.2 ∧ z.1 ≠ z.2}
    have hP : IsCompact P :=
      ((disk_compact g).prod (disk_compact g)).inter_right (isClosed_dbl hp)
    have h1 : closure N ⊆ Prod.fst '' P :=
      closure_minimal
        (by
          rintro x ⟨hx, x', hx', hne, he⟩
          exact ⟨(x, x'), ⟨⟨disk_sub g hx, disk_sub g hx'⟩, he.symm, hne.symm⟩, rfl⟩)
        (hP.image continuous_fst).isClosed
    intro x hx
    obtain ⟨⟨_, x'⟩, ⟨⟨-, h2⟩, h3, h4⟩, rfl⟩ := h1 hx
    exact ⟨x', h2, fun h => h4 h.symm, h3.symm⟩
  have hNo : IsOpen N := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, x', hx', hne, he⟩
    obtain ⟨U, U', hU, hU', hxU, hxU', hUU⟩ := t2_separation hne.symm
    have h1 : p '' (U' ∩ D) ∈ 𝓝 (p x) :=
      he ▸
        (hp.isOpenMap _ (hU'.inter (disk_open g))).mem_nhds (mem_image_of_mem _ ⟨hxU', hx'⟩)
    filter_upwards [hU.mem_nhds hxU, (disk_open g).mem_nhds hx,
      hp.continuous.continuousAt h1] with y hy hyD hyp
    obtain ⟨y', ⟨hy1, hy2⟩, hy3⟩ := hyp
    exact ⟨hyD, y', hy2, fun h => disjoint_left.1 hUU hy (h ▸ hy1), hy3⟩
  have hpre : IsPreconnected D :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ g.continuous.continuousOn
  have hN : N = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hne
    have h1 : D ⊆ N :=
      hpre.subset_of_closure_inter_subset hNo ⟨x, hx.1, hx⟩
        (by
          rintro y ⟨hy, hyD⟩
          obtain ⟨y', h2, h3, h4⟩ := hcl y hy
          rcases disk_union g h2 with h | h
          · exact ⟨hyD, y', h, h3, h4⟩
          · exact absurd h4.symm (hd y hyD y' h))
    have h2 : g 1 ∈ g '' sphere 0 1 := mem_image_of_mem _ (by simp)
    have h3 : g 1 ∈ closure N :=
      closure_mono h1
        (by rw [hD, disk_closure]; exact image_mono sphere_subset_closedBall h2)
    obtain ⟨y', h4, h5, h6⟩ := hcl _ h3
    rcases disk_union g h4 with h | h
    · exact hd y' h _ h2 h6
    · exact h5 (hJ h h2 h6)
  intro x hx y hy he
  rcases disk_union g hx with h | h <;> rcases disk_union g hy with h' | h'
  · by_contra hne
    exact (hN ▸ (⟨h, y, h', Ne.symm hne, he.symm⟩ : x ∈ N) : x ∈ (∅ : Set ℂ))
  · exact absurd he (hd x h y h')
  · exact absurd he.symm (hd y h' x h)
  · exact hJ h h' he

omit [T2Space Y] in
theorem no_lift (hp : IsCoveringMap p) (hJ : InjOn p (g '' sphere 0 1))
    {α : unitInterval → ℂ} (hα : Continuous α) (hαJ : ∀ y, α y ∈ g '' sphere 0 1)
    (h0 : ∀ x ∈ g '' ball 0 1, p x ≠ p (α 0)) (y : unitInterval) :
    ∀ x ∈ g '' ball 0 1, p x ≠ p (α y) :=
  by
  intro x hx he
  obtain ⟨Γ, ⟨h1, h2⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts
      (⟨p ∘ α, hp.continuous.comp hα⟩ : C(unitInterval, Y)) y x he
  have h2' : ∀ t, p (Γ t) = p (α t) := fun t => congrFun h2 t
  let T : Set unitInterval := Γ ⁻¹' (g '' ball 0 1)
  have hT : IsOpen T := (disk_open g).preimage Γ.continuous
  have hy : y ∈ T := show Γ y ∈ _ from h1 ▸ hx
  have h0' : (0 : unitInterval) ∉ T := fun h => h0 _ h (h2' 0)
  have h3 : ∃ t ∈ closure T, t ∉ T := by
    by_contra! h
    have h4 : IsClopen T := ⟨closure_eq_iff_isClosed.1 (subset_closure.antisymm' h), hT⟩
    exact h0' (h4.eq_univ ⟨y, hy⟩ ▸ mem_univ _)
  obtain ⟨t, ht, htT⟩ := h3
  have h4 : Γ t ∈ g '' closedBall 0 1 := by
    rw [← disk_closure]; exact map_mem_closure Γ.continuous ht fun s hs => hs
  have h5 : Γ t ∈ g '' sphere 0 1 := (disk_union g h4).resolve_left htT
  have h6 : (Γ : unitInterval → ℂ) = α :=
    hp.eq_of_comp_eq Γ.continuous hα h2 t (hJ h5 (hαJ t) (h2' t))
  exact disk_disj g hx (by rw [← h1, h6]; exact hαJ y)

end disk

/-! ## 2. Alexander's trick -/

/-- the cone over a map of the circle -/
def cone (β : ℂ → ℂ) (z : ℂ) : ℂ := ‖z‖ * β ((‖z‖ : ℂ)⁻¹ * z)

section cone
variable {β : ℂ → ℂ}

lemma unit_mem {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ)⁻¹ * z ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, norm_real, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

lemma cone_norm (hm : MapsTo β (sphere 0 1) (sphere 0 1)) (z : ℂ) : ‖cone β z‖ = ‖z‖ :=
  by
  by_cases hz : z = 0
  · simp [cone, hz]
  · rw [cone, norm_mul, norm_real, norm_norm, mem_sphere_zero_iff_norm.1 (hm (unit_mem hz)),
      mul_one]

lemma cone_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : cone β z = β z := by
  rw [mem_sphere_zero_iff_norm] at hz; simp [cone, hz]

lemma cone_cont (hc : ContinuousOn β (sphere 0 1))
    (hm : MapsTo β (sphere 0 1) (sphere 0 1)) : Continuous (cone β) :=
  by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : cone β 0 = 0 := by simp [cone]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [cone_norm hm]
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · have h1 : ContinuousAt (fun z : ℂ => (‖z‖ : ℂ)⁻¹ * z) z :=
      by
      have : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
      exact
        ((continuous_ofReal.comp continuous_norm).continuousAt.inv₀ this).mul
          continuousAt_id
    have h2 :
      Tendsto (fun z : ℂ => (‖z‖ : ℂ)⁻¹ * z) (𝓝 z) (𝓝[sphere 0 1] ((‖z‖ : ℂ)⁻¹ * z)) :=
      tendsto_nhdsWithin_iff.2
        ⟨h1, by filter_upwards [isOpen_ne.mem_nhds hz] with w hw using unit_mem hw⟩
    exact
      ((continuous_ofReal.comp continuous_norm).continuousAt).mul
        ((hc _ (unit_mem hz)).tendsto.comp h2)

lemma cone_inj (hm : MapsTo β (sphere 0 1) (sphere 0 1)) (hi : InjOn β (sphere 0 1)) :
    Injective (cone β) := by
  intro z w h
  have h1 : ‖z‖ = ‖w‖ := by rw [← cone_norm hm z, h, cone_norm hm]
  by_cases hz : z = 0
  · rw [hz, norm_zero] at h1; rw [hz, norm_eq_zero.1 h1.symm]
  · have h0 : (‖w‖ : ℂ) ≠ 0 := by rw [← h1]; exact ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have hw : w ≠ 0 := fun h' => by rw [h', norm_zero] at h1; exact hz (norm_eq_zero.1 h1)
    have e1 := unit_mem hz
    rw [cone, cone, h1] at h
    rw [h1] at e1
    have h2 := hi e1 (unit_mem hw) (mul_left_cancel₀ h0 h)
    exact mul_left_cancel₀ (inv_ne_zero h0) h2

lemma cone_surj (hm : SurjOn β (sphere 0 1) (sphere 0 1)) (w : ℂ) : ∃ z, cone β z = w :=
  by
  by_cases hw : w = 0
  · exact ⟨0, by simp [cone, hw]⟩
  · obtain ⟨u, hu, h⟩ := hm (unit_mem hw)
    have hn : ‖(‖w‖ : ℂ) * u‖ = ‖w‖ := by
      rw [norm_mul, norm_real, norm_norm, mem_sphere_zero_iff_norm.1 hu, mul_one]
    have h0 : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    refine ⟨‖w‖ * u, ?_⟩
    rw [cone, hn, inv_mul_cancel_left₀ h0, h, mul_inv_cancel_left₀ h0]

end cone

/-! ## 3. The square -/

/-- The closed unit square represented as a product of unit intervals. -/
abbrev Sq : Type := unitInterval × unitInterval

/-- the open square -/
def Os : Set Sq := Ioo 0 1 ×ˢ Ioo 0 1

/-- the closed square is a closed disk -/
lemma exists_sq :
    ∃ k : Sq → ℂ,
      Continuous k ∧
        Injective k ∧ range k = closedBall 0 1 ∧ (∀ z, k z ∈ ball (0 : ℂ) 1 ↔ z ∈ Os) :=
  by
  have hc : Convex ℝ (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage imLm)
  have hint : interior (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) = Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1 :=
    by rw [interior_reProdIm, interior_Icc]
  have hcl : closure (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 :=
    (isClosed_Icc.reProdIm isClosed_Icc).closure_eq
  obtain ⟨h, h1, h2, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
      (by rw [hint]; exact ⟨⟨1 / 2, 1 / 2⟩, by constructor <;> constructor <;> norm_num⟩)
      (isCompact_Icc.reProdIm isCompact_Icc).isBounded
  rw [hint] at h1
  rw [hcl] at h2
  have hι : Continuous fun z : Sq => (⟨z.1, z.2⟩ : ℂ) :=
    by
    have :
      (fun z : Sq => (⟨z.1, z.2⟩ : ℂ)) = fun z : Sq =>
        ((z.1 : ℝ) : ℂ) + ((z.2 : ℝ) : ℂ) * I :=
      by funext z; exact (mk_eq_add_mul_I _ _)
    rw [this]; fun_prop
  refine ⟨fun z => h ⟨z.1, z.2⟩, h.continuous.comp hι, fun z w e => ?_, ?_, fun z => ?_⟩
  · have e := h.injective e
    exact Prod.ext (Subtype.ext (congrArg re e)) (Subtype.ext (congrArg im e))
  · rw [← h2]; ext w; constructor
    · rintro ⟨z, rfl⟩; exact mem_image_of_mem _ ⟨z.1.property, z.2.property⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨(⟨z.re, hz.1⟩, ⟨z.im, hz.2⟩), rfl⟩
  · rw [← h1, h.injective.mem_set_image]; rfl

/-- **Filling a Jordan curve by a square**, from Schoenflies (`hS`, ACCEPTED). -/
theorem fill (hS : Annul.Schoenflies) {B : Sq → ℂ} (hc : ContinuousOn B Osᶜ) (hi : InjOn B Osᶜ) :
    ∃ (g : ℂ ≃ₜ ℂ) (Ψ : Sq → ℂ), Continuous Ψ ∧ Injective Ψ ∧ (∀ z ∉ Os, Ψ z = B z)
        ∧ g '' sphere 0 1 = B '' Osᶜ ∧ range Ψ = g '' closedBall 0 1 ∧ Ψ '' Os = g '' ball 0 1 := by
  obtain ⟨k, k1, k2, k3, k4⟩ := exists_sq
  -- the inverse of `k`
  have hemb := k1.isClosedEmbedding k2
  have hk : ∀ w ∈ closedBall (0 : ℂ) 1, k (invFun k w) = w := fun w hw => invFun_eq (by
      rw [← k3] at hw; exact hw)
  have hkl : ∀ z, invFun k (k z) = z := leftInverse_invFun k2
  have hkc : ContinuousOn (invFun k) (closedBall 0 1) := by
    rw [hemb.isEmbedding.continuousOn_iff]; exact continuousOn_id.congr hk
  have hks : MapsTo (invFun k) (sphere 0 1) Osᶜ := fun w hw h => by
    rw [← k4, hk w (sphere_subset_closedBall hw)] at h
    exact absurd (mem_sphere.1 hw) (mem_ball.1 h).ne
  have hks' : ∀ z ∉ Os, k z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    have h1 : k z ∈ closedBall (0 : ℂ) 1 := k3 ▸ mem_range_self z
    rw [← ball_union_sphere] at h1
    exact h1.resolve_left fun h => hz ((k4 z).1 h)
  let β₀ : ℂ → ℂ := fun w => B (invFun k w)
  have b1 : ContinuousOn β₀ (sphere 0 1) := hc.comp (hkc.mono sphere_subset_closedBall) hks
  have b2 : InjOn β₀ (sphere 0 1) := fun w hw w' hw' h => by
    rw [← hk w (sphere_subset_closedBall hw), ← hk w' (sphere_subset_closedBall hw'), hi (hks hw)
        (hks hw') h]
  have b3 : β₀ '' sphere 0 1 = B '' Osᶜ := by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩; exact mem_image_of_mem _ (hks hu)
    · rintro ⟨z, hz, rfl⟩; exact ⟨k z, hks' z hz, by simp only [β₀, hkl]⟩
  -- the loop
  let e : ℝ → ℂ := fun t => exp (2 * π * I * t)
  have e1 : ∀ t, e t ∈ sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, show e t = exp ((2 * π * t : ℝ) * I)
        by simp only [e]; congr 1; push_cast; ring, norm_exp_ofReal_mul_I]
  have e2 : InjOn e (Ico 0 1) := fun s hs t ht h => by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    have h1 : (s : ℂ) = t + n := by
      have := two_pi_I_ne_zero
      apply mul_left_cancel₀ this; rw [hn]; ring
    have h2 : s = t + n := by exact_mod_cast h1
    have h3 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h4 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
    have h5 : n = 0 := by
      have : n < 1 := by exact_mod_cast h3
      have : -1 < n := by exact_mod_cast h4
      omega
    rw [h2, h5]; simp
  have e3 : e '' Icc 0 1 = sphere 0 1 := by
    refine Subset.antisymm (by rintro _ ⟨t, -, rfl⟩; exact e1 t) fun w hw => ?_
    rw [mem_sphere_zero_iff_norm] at hw
    have h1 : w = exp (arg w * I) := by
      have := norm_mul_exp_arg_mul_I w; rw [hw] at this; simpa using this.symm
    have hp := Real.pi_pos
    rcases le_or_gt 0 (arg w) with h | h
    · refine ⟨arg w / (2 * π), ⟨by positivity, (div_le_one (by positivity)).2 (by
        linarith [arg_le_pi w])⟩, ?_⟩
      conv_rhs => rw [h1]
      simp only [e]; congr 1; push_cast; field_simp
    · refine ⟨arg w / (2 * π) + 1, ⟨?_, ?_⟩, ?_⟩
      · have : -1 ≤ arg w / (2 * π) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [neg_pi_lt_arg w]
        linarith
      · have : arg w / (2 * π) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.le (by positivity)
        linarith
      · conv_rhs => rw [h1]
        have : 2 * π * I * ((arg w / (2 * π) + 1 : ℝ) : ℂ) = arg w * I + 2 * π * I :=
            by push_cast; field_simp
        simp only [e]; rw [this, exp_add, exp_two_pi_mul_I, mul_one]
  obtain ⟨g, hg⟩ := hS (fun t => β₀ (e t)) (b1.comp (by fun_prop) fun t _ => e1 t) (by
      have : e 0 = e 1 := by simp [e, exp_two_pi_mul_I]
      simp only [this]) fun s hs t ht h => e2 hs ht (b2 (e1 s) (e1 t) h)
  have hg' : g '' sphere 0 1 = β₀ '' sphere 0 1 := by rw [hg, ← e3, image_image]
  let β : ℂ → ℂ := fun w => g.symm (β₀ w)
  have c1 : ContinuousOn β (sphere 0 1) := g.symm.continuous.comp_continuousOn b1
  have c2 : InjOn β (sphere 0 1) := fun w hw w' hw' h => b2 hw hw' (g.symm.injective h)
  have c3 : MapsTo β (sphere 0 1) (sphere 0 1) := fun w hw => by
    obtain ⟨u, hu, h⟩ : β₀ w ∈ g '' sphere 0 1 := hg' ▸ mem_image_of_mem _ hw
    simp only [β]; rw [← h, g.symm_apply_apply]; exact hu
  have c4 : SurjOn β (sphere 0 1) (sphere 0 1) := fun w hw => by
    obtain ⟨u, hu, h⟩ : g w ∈ β₀ '' sphere 0 1 := hg' ▸ mem_image_of_mem _ hw
    exact ⟨u, hu, by simp only [β]; rw [h, g.symm_apply_apply]⟩
  have hb : cone β '' ball 0 1 = ball 0 1 := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; rw [mem_ball_zero_iff] at hz ⊢; rwa [cone_norm c3]
    · intro hw; obtain ⟨z, rfl⟩ := cone_surj c4 w
      exact mem_image_of_mem _ (by rw [mem_ball_zero_iff] at hw ⊢; rwa [cone_norm c3] at hw)
  have hb' : cone β '' closedBall 0 1 = closedBall 0 1 := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; rw [mem_closedBall_zero_iff] at hz ⊢; rwa [cone_norm c3]
    · intro hw; obtain ⟨z, rfl⟩ := cone_surj c4 w
      exact mem_image_of_mem _ (by rw [mem_closedBall_zero_iff] at hw ⊢; rwa [cone_norm c3] at hw)
  refine ⟨g, fun z => g (cone β (k z)), g.continuous.comp ((cone_cont c1 c3).comp k1),
      fun z w h => k2 (cone_inj c3 c2 (g.injective h)), fun z hz => ?_, by rw [hg', b3], ?_, ?_⟩
  · dsimp only; rw [cone_sphere (hks' z hz)]; simp only [β, β₀, hkl, g.apply_symm_apply]
  · rw [show (fun z => g (cone β (k z))) = g ∘ cone β ∘ k from rfl, range_comp, range_comp, k3, hb']
  · have h1 : k '' Os = ball 0 1 := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact (k4 z).2 hz
      · intro hw
        have h2 := hk w (ball_subset_closedBall hw)
        exact ⟨invFun k w, (k4 _).1 (by rwa [h2]), h2⟩
    rw [show (fun z => g (cone β (k z))) = g ∘ cone β ∘ k from rfl, image_comp, image_comp, h1, hb]

end MLC.RectF
