/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.HybridLeaf
public import LeanPool.MandelbrotLocalConnectivity.PrimModel
public import LeanPool.MandelbrotLocalConnectivity.PlanarPairs
public import LeanPool.MandelbrotLocalConnectivity.LemmaA2

/-! # Primitive copies: the wiring of [Jas26a, Sections 5 to 9]

`primitive` gives `Height.PrimitiveCopies T` and `ChartsAt T (Omega T L)` for all `L ≥ L₀`, which
is everything `MLC.mlc` needs about primitive copies, from linear amplification
(`Height.Theorem31`, NEW) and accepted facts. `mlc` puts this into the main reduction.

The parts come from separate files that state the same facts in different forms. The translations
proved here:
* `HC.QL` (Riemann maps with `g(ψ t) = φ(t²)`) and the counting definition of proper maps of
  degree two in `Pseudo.Adm`, `Pseudo.QuadLike`, `Funnel.Recovered`: `quadLike_of_ql`, `adm_hc`;
  conversely
  `ql_of_proper`, `adm_pseudo`, which use the Riemann mapping theorem. `isDisk_unif`: a bounded
  conformal disk has connected complement;
* `HC.Linked` (a path in the space of pairs) and `Pseudo.ClassIn` (components of the quotient
  `𝒞_p`): `linked_iff`;
* the modulus bound `mod (V \ V') ≥ m₀` of Proposition 6.1 and `V' ⊆ φ(D_θ)` of Section 8.1, `θ =
  1 - e^{-2π/m₀}/8`: `well`, `bd_of_recovered`;
* the filled Julia set of the restriction found by Proposition 6.1 and the small filled Julia set
  of the copy: `McM71` in `new8`;
* the hypotheses of Proposition 6.1 for `f_c` itself: `planarPair_id`, `case_a`. -/

@[expose] public section

namespace MLC.Primitive

open Set Filter Topology Metric Asymptotics

/-! ## 1. Conformal disks -/

/-- The conformal image of the unit disk has connected complement. -/
lemma isDisk_unif {ψ : ℂ → ℂ} {V : Set ℂ} {a : ℂ} (h : Unif ψ V a) (hb : Bornology.IsBounded V)
    : Funnel.IsDisk V := by
  have hVo : IsOpen V := HC.isOpen_unif h
  refine ⟨hVo, ⟨⟨a, HC.mem_unif h⟩, HC.isPreconnected_unif h⟩, ?_⟩
  -- the complement of the image of a smaller closed disk is connected
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ u v, u ∉ ψ '' closedBall 0 r → v ∉ ψ '' closedBall 0 r →
      v ∈ connectedComponentIn (ψ '' closedBall 0 r)ᶜ u := by
    intro r hr u v hu hv
    have hrb : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
    let φ : closedBall (0 : ℂ) r → ℂ := fun x => ψ x
    have hφ : Continuous φ := h.diff.continuousOn.comp_continuous continuous_subtypeVal fun x =>
        hrb x.property
    have hran : range φ = ψ '' closedBall 0 r := by rw [image_eq_range]
    have : CompactSpace (closedBall (0 : ℂ) r) := isCompact_iff_compactSpace.1
        (isCompact_closedBall 0 r)
    rw [← hran] at hu hv ⊢
    refine Pseudo.same_of_log hφ ?_
    have hsm : ∀ (s : unitInterval) (x : closedBall (0 : ℂ) r), (s : ℂ) * (x : ℂ)
        ∈ closedBall (0 : ℂ) r := fun s x => by
      have h1 := mem_closedBall_zero_iff.1 x.property
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg s.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans h1
    have hψs : Continuous fun q : unitInterval × closedBall (0 : ℂ) r => ψ ((q.1 : ℂ) * (q.2 : ℂ))
        :=
      h.diff.continuousOn.comp_continuous (by fun_prop) fun q => hrb (hsm q.1 q.2)
    have hne : ∀ w ∉ range φ, ∀ s x, ψ ((s : unitInterval) * ((x : closedBall (0 : ℂ) r) : ℂ))
        - w ≠ 0 := fun w hw s x h1 =>
      hw ⟨⟨_, hsm s x⟩, sub_eq_zero.1 h1⟩
    have := Pseudo.hasLog_const (P := unitInterval) (r := fun x y => φ x = φ y)
      (q := fun q => (ψ ((q.1 : ℂ) * (q.2 : ℂ)) - u) / (ψ ((q.1 : ℂ) * (q.2 : ℂ)) - v)) (s₀ := 0)
          (s := 1)
      ((hψs.sub continuous_const).div (hψs.sub continuous_const) fun q => hne v hv _ _)
      (fun q => div_ne_zero (hne u hu _ _) (hne v hv _ _))
      (fun s x y hxy => by
        have : x = y := Subtype.ext (h.inj (hrb x.property) (hrb y.property) hxy)
        rw [this])
      ⟨fun _ => Complex.log ((ψ 0 - u) / (ψ 0 - v)), continuous_const, fun _ _ _ => rfl, fun x => by
        have h0 : ∀ w ∉ range φ, ψ 0 - w ≠ 0 := fun w hw h1 => hw ⟨⟨0, mem_closedBall_self
            hr.1.le⟩, sub_eq_zero.1 h1⟩
        rw [Complex.exp_log (div_ne_zero (h0 u hu) (h0 v hv))]; simp⟩
    simpa using this
  rw [isPreconnected_closed_iff]
  intro A B hA hB hcov hAne hBne
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  -- one of the two pieces is bounded
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ V ⊆ closedBall 0 R := by
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    exact ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hext := (Pseudo.conn_ext hR0).isPreconnected
  have hextV : (closedBall (0 : ℂ) R)ᶜ ⊆ Vᶜ := compl_subset_compl.2 hR
  have main : ∀ A B : Set ℂ, IsClosed A → IsClosed B → Vᶜ ⊆ A ∪ B → (Vᶜ ∩ A).Nonempty → (Vᶜ ∩
      B).Nonempty → Vᶜ ∩ (A ∩ B) = ∅ →
      ¬ ((closedBall (0 : ℂ) R)ᶜ ∩ B).Nonempty → False := by
    intro A B hA hB hcov ⟨x, hxV, hxA⟩ ⟨y, hyV, hyB⟩ hcon hne
    set B' := Vᶜ ∩ B with hB'
    have hB'c : IsCompact B' := by
      refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (hVo.isClosed_compl.inter hB)
          fun z hz => ?_
      by_contra h1; exact hne ⟨z, h1, hz.2⟩
    have hA'c : IsClosed (Vᶜ ∩ A) := hVo.isClosed_compl.inter hA
    have hsub : B' ⊆ (Vᶜ ∩ A)ᶜ := fun z hz h1 => by
      have : z ∈ Vᶜ ∩ (A ∩ B) := ⟨hz.1, h1.2, hz.2⟩
      rw [hcon] at this; exact this
    obtain ⟨O, hO, hBO, hOA, hOc⟩ := exists_open_between_and_isCompact_closure hB'c
        hA'c.isOpen_compl hsub
    have hfr : frontier O ⊆ V := fun z hz => by
      by_contra h1
      rcases hcov h1 with h2 | h2
      · exact hOA (frontier_subset_closure hz) ⟨h1, h2⟩
      · exact (hO.frontier_eq ▸ hz).2 (hBO ⟨h1, h2⟩)
    have hfc : IsCompact (frontier O) := hOc.of_isClosed_subset isClosed_frontier
        frontier_subset_closure
    obtain ⟨χ, hχ, hm, hl, hr⟩ := h.exists_inv
    obtain ⟨r, hr0, hfrr⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, frontier O ⊆ ψ '' closedBall 0 r := by
      have h1 : IsCompact (χ '' frontier O) := hfc.image_of_continuousOn (hχ.continuousOn.mono hfr)
      have h2 : χ '' frontier O ⊆ ball 0 1 := by rintro _ ⟨z, hz, rfl⟩; exact hm (hfr hz)
      obtain ⟨r, hr1, hr2⟩ : ∃ r < (1 : ℝ), χ '' frontier O ⊆ closedBall 0 r := by
        rcases (χ '' frontier O).eq_empty_or_nonempty with h3 | h3
        · exact ⟨0, one_pos, by rw [h3]; exact empty_subset _⟩
        · obtain ⟨z, hz, hz'⟩ := h1.exists_isMaxOn h3 continuous_norm.continuousOn
          exact ⟨‖z‖, mem_ball_zero_iff.1 (h2 hz), fun w hw => mem_closedBall_zero_iff.2 (hz' hw)⟩
      refine ⟨max r (1 / 2), ⟨by positivity, max_lt hr1 (by norm_num)⟩, fun z hz => ⟨χ z, ?_,
          hr z (hfr hz)⟩⟩
      exact closedBall_subset_closedBall (le_max_left _ _) (hr2 ⟨z, hz, rfl⟩)
    have hKV : ψ '' closedBall 0 r ⊆ V := by
      rw [← h.image]
      exact image_mono (closedBall_subset_ball hr0.2)
    have h1 := key r hr0 y x (fun h => hyV (hKV h)) (fun h => hxV (hKV h))
    -- the component of `y` stays in `O`
    have h2 : connectedComponentIn (ψ '' closedBall 0 r)ᶜ y ⊆ O := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hO
        ⟨y, mem_connectedComponentIn (fun h => hyV (hKV h)), hBO ⟨hyV, hyB⟩⟩ fun z hz => ?_
      by_contra h3
      exact connectedComponentIn_subset _ _ hz.2 (hfrr (hO.frontier_eq ▸ ⟨hz.1, h3⟩))
    exact hOA (subset_closure (h2 h1)) ⟨hxV, hxA⟩
  by_cases h1 : ((closedBall (0 : ℂ) R)ᶜ ∩ B).Nonempty
  · refine main B A hB hA (by rwa [union_comm]) hBne hAne (by rwa [inter_comm B A]) fun h2 => ?_
    obtain ⟨z, hz⟩ := isPreconnected_closed_iff.1 hext A B hA hB (hextV.trans hcov) h2 h1
    have : z ∈ Vᶜ ∩ (A ∩ B) := ⟨hextV hz.1, hz.2⟩
    rw [hcon] at this; exact this
  · exact main A B hA hB hcov hAne hBne hcon h1

/-! ## 2. Quadratic-like maps: the two definitions -/

section ql
variable {g : ℂ → ℂ} {E V : Set ℂ}

lemma ql_bdd (h : HC.QL g E V) : Bornology.IsBounded E := h.2.1.isBounded.subset subset_closure

lemma ql_image (h : HC.QL g E V) : g '' E = V := by
  refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact h.mapsTo hz) ?_
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  rw [← h2.image]
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
  have ht : t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hs ⊢
    rw [norm_pow] at hs
    by_contra h4; push Not at h4; nlinarith
  exact ⟨ψ t, h1.image ▸ ⟨t, ht, rfl⟩, h3 t ht⟩

/-- the fibers of a quadratic-like map in the coordinates `ψ, φ` -/
lemma ql_fiber {ψ φ : ℂ → ℂ} (h1 : Unif ψ E 0) (h2 : Unif φ V (g 0)) (h3 : ∀ t ∈ ball (0 : ℂ) 1,
    g (ψ t) = φ (t ^ 2))
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : E ∩ g ⁻¹' {φ (t ^ 2)} = {ψ t, ψ (-t)} := by
  have hnt : -t ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    rw [← h1.image] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    rw [mem_preimage, h3 s hs] at hz'
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h2.inj (HC.sq_mem_ball hs) (HC.sq_mem_ball ht) hz')
        with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨h1.image ▸ ⟨t, ht, rfl⟩, h3 t ht⟩
    · refine ⟨h1.image ▸ ⟨-t, hnt, rfl⟩, ?_⟩
      rw [mem_preimage, h3 _ hnt, neg_sq]; rfl

lemma ql_crit (h : HC.QL g E V) : ∀ ζ ∈ E, g ζ = g 0 → ζ = 0 := by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  intro ζ hζ he
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h4 := ql_fiber h1 h2 h3 h0
  have : ζ ∈ E ∩ g ⁻¹' {φ (0 ^ 2)} := ⟨hζ, by rw [mem_preimage, he]; simp [h2.zero]⟩
  rw [h4] at this
  simpa [h1.zero] using this

lemma ql_two (h : HC.QL g E V) : ∀ w ∈ V, w ≠ g 0 → (E ∩ g ⁻¹' {w}).ncard = 2 := by
  intro w hw hne
  rw [← ql_image h] at hw
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  obtain ⟨z, hz, rfl⟩ := hw
  rw [← h1.image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hnt : -t ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
  rw [h3 t ht, ql_fiber h1 h2 h3 ht]
  refine ncard_pair fun he => hne ?_
  have h4 : t = 0 := by have := h1.inj ht hnt he; linear_combination (1 / 2 : ℂ) * this
  rw [h4, h1.zero]

lemma ql_proper (h : HC.QL g E V) : ∀ C ⊆ V, IsCompact C → IsCompact (E ∩ g ⁻¹' C) := by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  intro C hC hCc
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h2.exists_inv
  have k1 : IsCompact (χ '' C) := hCc.image_of_continuousOn (hχ.continuousOn.mono hC)
  have k2 : χ '' C ⊆ ball 0 1 := by rintro _ ⟨z, hz, rfl⟩; exact hm (hC hz)
  have k3 : IsCompact ((fun t : ℂ => t ^ 2) ⁻¹' (χ '' C)) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (k1.isClosed.preimage (by
        fun_prop)) fun t ht => ?_
    have h4 := mem_ball_zero_iff.1 (k2 ht)
    rw [mem_closedBall_zero_iff]; rw [norm_pow] at h4
    by_contra h5; push Not at h5; nlinarith
  have k4 : (fun t : ℂ => t ^ 2) ⁻¹' (χ '' C) ⊆ ball 0 1 := fun t ht => by
    have h4 := mem_ball_zero_iff.1 (k2 ht)
    rw [mem_ball_zero_iff]; rw [norm_pow] at h4
    by_contra h5; push Not at h5; nlinarith
  have : E ∩ g ⁻¹' C = ψ '' ((fun t : ℂ => t ^ 2) ⁻¹' (χ '' C)) := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      rw [← h1.image] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      refine ⟨t, ⟨g (ψ t), hz', ?_⟩, rfl⟩
      rw [h3 t ht, hl _ (HC.sq_mem_ball ht)]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨h1.image ▸ ⟨t, k4 ht, rfl⟩, ?_⟩
      rw [mem_preimage, h3 t (k4 ht)]
      obtain ⟨w, hw, he⟩ := ht
      change χ w = t ^ 2 at he
      rw [← he, hr w (hC hw)]; exact hw
  rw [this]
  exact k3.image_of_continuousOn (h1.diff.continuousOn.mono k4)

/-- **`QL` gives `QuadLike`**, with the filled Julia set `Kf`. -/
lemma quadLike_of_ql (h : HC.QL g E V) (hV : Bornology.IsBounded V) (hc : IsConnected (HC.Kf g E)) :
    Pseudo.QuadLike g E V (HC.Kf g E) := by
  have h' := h
  obtain ⟨⟨ψ, φ, h1, h2, -⟩, h4, h5⟩ := h
  refine ⟨isDisk_unif h1 (ql_bdd h'), isDisk_unif h2 hV, h4, h5, h'.diff, ql_image h',
      ql_proper h', ⟨g 0, h'.mapsTo h'.zero_mem, ⟨0, ?_⟩, ql_two h'⟩, rfl, hc⟩
  ext z
  constructor
  · rintro ⟨hz, hz'⟩; exact ql_crit h' z hz hz'
  · rintro rfl; exact ⟨h'.zero_mem, rfl⟩

end ql

/-- **`HC.Adm` gives `Pseudo.Adm`** (note the order of the arguments `c`, `p`). -/
lemma adm_hc {p : ℕ} {c : ℂ} {E V : Set ℂ} (A : HC.Adm p c E V) : Pseudo.Adm c p E V := by
  have hVb : Bornology.IsBounded V := isBounded_ball.subset A.sub
  obtain ⟨⟨ψ, φ, h1, h2, -⟩, h4, h5⟩ := A.ql
  exact ⟨isDisk_unif h2 hVb, isDisk_unif h1 (ql_bdd A.ql), h4, h5, A.sub, A.ql.zero_mem, A.zp,
      ql_image A.ql, ql_proper A.ql, ql_crit A.ql, ql_two A.ql,
    fun i h1 h2 => A.im i (Finset.mem_Ico.2 ⟨h1, h2⟩), fun i h1 h2 => A.disjV i (Finset.mem_Ico.2
        ⟨h1, h2⟩),
    fun i j h1 h2 h3 h4 h5 => A.disj i (Finset.mem_Ico.2 ⟨h1, h2⟩) j (Finset.mem_Ico.2 ⟨h3, h4⟩) h5⟩

/-! ## 3. The converse, by the Riemann mapping theorem -/

/-- `Ident.RiemannMapping` for the disks of `MLC/Funnel.lean`. -/
lemma unif_of_isDisk (hRM : Ident.RiemannMapping) {V : Set ℂ} (hV : Funnel.IsDisk V)
    (hb : Bornology.IsBounded V) {a : ℂ} (ha : a ∈ V) :
    ∃ φ, Unif φ V a := by
  have hne : V ≠ univ := fun h => NormedSpace.unbounded_univ ℂ ℂ (h ▸ hb)
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  obtain ⟨φ, χ, h1, h2, h3, h4, h5, h6, h7⟩ := hRM V hV.1 hV.2.1.isPreconnected hne (fun K hK hKc
      x hxK hx => by
    by_contra hxV
    have h1 : Vᶜ ⊆ connectedComponentIn Kᶜ x := hV.2.2.subset_connectedComponentIn hxV
        (compl_subset_compl.2 hK)
    have h2 := (hx.subset h1).union hb
    rw [compl_union_self] at h2
    exact NormedSpace.unbounded_univ ℂ ℂ h2) a ha
  refine ⟨φ, h1, fun s hs t ht he => by rw [← h5 s hs, he, h5 t ht], ?_, h7⟩
  exact Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact h2 ht) fun x hx => ⟨χ x, h4 hx, h6 x hx⟩

/-- **From the counting definition to (8.1)**: a proper map of disks with one double point `0`
over `g 0` is `t ↦ t²` in suitable Riemann maps. -/
lemma ql_of_proper (hRM : Ident.RiemannMapping) {g : ℂ → ℂ} {E V : Set ℂ} (hE : Funnel.IsDisk E)
    (hV : Funnel.IsDisk V) (hVb : Bornology.IsBounded V)
    (hEc : IsCompact (closure E)) (hEV : closure E ⊆ V) (h0 : (0 : ℂ) ∈ E) (hg : DifferentiableOn
        ℂ g E) (him : g '' E = V)
    (hpr : ∀ C ⊆ V, IsCompact C → IsCompact (E ∩ g ⁻¹' C)) (hcr : ∀ ζ ∈ E, g ζ = g 0 → ζ = 0)
    {a : ℂ} (ha : a ≠ 0) (hexp : (fun z => g z - g 0 - a * z ^ 2) =O[𝓝 0] fun z : ℂ => z ^ 3)
        : HC.QL g E V := by
  have hmap : MapsTo g E V := fun z hz => him ▸ ⟨z, hz, rfl⟩
  obtain ⟨ψ, hψ⟩ := unif_of_isDisk hRM hE (hEc.isBounded.subset subset_closure) h0
  obtain ⟨φ, hφ⟩ := unif_of_isDisk hRM hV hVb (hmap h0)
  obtain ⟨χ, hχ, hm, hl, hr⟩ := hφ.exists_inv
  obtain ⟨ξ, hξ, hξm, hξl, hξr⟩ := hψ.exists_inv
  have hψE : MapsTo ψ (ball 0 1) E := fun t ht => hψ.image ▸ ⟨t, ht, rfl⟩
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hbo : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  set h : ℂ → ℂ := fun t => χ (g (ψ t)) with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := hχ.comp (hg.comp hψ.diff hψE) fun t ht => hmap
      (hψE ht)
  have hhm : MapsTo h (ball 0 1) (ball 0 1) := fun t ht => hm (hmap (hψE ht))
  have hχ0 : χ (g 0) = 0 := by rw [← hφ.zero, hl 0 b0]
  have hh0 : h 0 = 0 := by simp only [hh, hψ.zero, hχ0]
  have hφh : ∀ t ∈ ball (0 : ℂ) 1, φ (h t) = g (ψ t) := fun t ht => hr _ (hmap (hψE ht))
  have hg0 : HasDerivAt g 0 0 := by
    have e1 : (fun z => g z - g 0) =O[𝓝 0] fun z : ℂ => z ^ 2 := by
      have e2 : (fun z : ℂ => z ^ 3) =O[𝓝 0] fun z : ℂ => z ^ 2 := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
        have := mem_ball_zero_iff.1 hz
        rw [norm_pow, norm_pow, one_mul]
        exact pow_le_pow_of_le_one (norm_nonneg _) this.le (by norm_num)
      exact ((hexp.trans e2).add ((isBigO_refl (fun z : ℂ => z ^ 2) _).const_mul_left
          a)).congr_left fun z => by ring
    rw [hasDerivAt_iff_isLittleO]
    have e3 : (fun z : ℂ => z ^ 2) =o[𝓝 0] fun z : ℂ => z := by
      have := isLittleO_pow_pow (𝕜 := ℂ) (m := 1) (n := 2) (by norm_num)
      simpa using this
    simpa using e1.trans_isLittleO e3
  have hdψ := (hψ.diff.differentiableAt (hbo.mem_nhds b0)).hasDerivAt
  have hh1 : deriv h 0 = 0 := by
    have d1 : HasDerivAt g 0 (ψ 0) := by rwa [hψ.zero]
    have d2 := (hχ.differentiableAt (hV.1.mem_nhds (hmap h0))).hasDerivAt
    rw [show g 0 = g (ψ 0) by rw [hψ.zero]] at d2
    have := (HasDerivAt.comp (0 : ℂ) d2 (HasDerivAt.comp (0 : ℂ) d1 hdψ)).deriv
    simpa [Function.comp_def] using this
  -- `h = t² q`
  set q : ℂ → ℂ := dslope (dslope h 0) 0 with hq
  have hqd : DifferentiableOn ℂ q (ball 0 1) :=
    (Complex.differentiableOn_dslope (hbo.mem_nhds b0)).2 ((Complex.differentiableOn_dslope
        (hbo.mem_nhds b0)).2 hhd)
  have hhq : ∀ t, h t = t ^ 2 * q t := fun t => by
    have e1 := sub_smul_dslope h 0 t
    have e2 := sub_smul_dslope (dslope h 0) 0 t
    rw [dslope_same, hh1] at e2
    rw [hh0] at e1
    simp only [smul_eq_mul, sub_zero] at e1 e2
    rw [← e1, ← e2]; ring
  have hq0 : ∀ t ∈ ball (0 : ℂ) 1, q t ≠ 0 := by
    intro t ht hqt
    by_cases ht0 : t = 0
    · subst ht0
      -- then `g z - g 0 = O(z³)`
      have hqO : q =O[𝓝 0] fun t : ℂ => t := by
        have := (hqd.differentiableAt (hbo.mem_nhds b0)).isBigO_sub
        simpa [hqt] using this
      have hhO : h =O[𝓝 0] fun t : ℂ => t ^ 3 := by
        refine ((isBigO_refl (fun t : ℂ => t ^ 2) (𝓝 0)).mul hqO).congr (fun t => (hhq t).symm)
            fun t => by ring
      have hφO : (fun s => φ s - g 0) =O[𝓝 0] fun s : ℂ => s := by
        have := (hφ.diff.differentiableAt (hbo.mem_nhds b0)).isBigO_sub
        simpa [hφ.zero] using this
      have hhc : Tendsto h (𝓝 0) (𝓝 0) := by
        have := (hhd.differentiableAt (hbo.mem_nhds b0)).continuousAt.tendsto; rwa [hh0] at this
      have hgψ : (fun t => g (ψ t) - g 0) =O[𝓝 0] fun t : ℂ => t ^ 3 := by
        refine ((hφO.comp_tendsto hhc).trans hhO).congr' ?_ EventuallyEq.rfl
        filter_upwards [hbo.mem_nhds b0] with t ht
        simp only [Function.comp, hφh t ht]
      have hξ0 : ξ 0 = 0 := by rw [← hψ.zero, hξl 0 b0, hψ.zero]
      have hξO : ξ =O[𝓝 0] fun z : ℂ => z := by
        have := (hξ.differentiableAt (hE.1.mem_nhds h0)).isBigO_sub
        simpa [hξ0] using this
      have hξc : Tendsto ξ (𝓝 0) (𝓝 0) := by
        have := (hξ.differentiableAt (hE.1.mem_nhds h0)).continuousAt.tendsto; rwa [hξ0] at this
      have hgO : (fun z => g z - g 0) =O[𝓝 0] fun z : ℂ => z ^ 3 := by
        refine ((hgψ.comp_tendsto hξc).trans (hξO.pow 3)).congr' ?_ EventuallyEq.rfl
        filter_upwards [hE.1.mem_nhds h0] with z hz
        simp only [Function.comp, hξr z hz]
      have h2 : (fun z : ℂ => a * z ^ 2) =O[𝓝 0] fun z : ℂ => z ^ 3 := (hgO.sub hexp).congr_left
          fun z => by ring
      have h3 : (fun z : ℂ => z ^ 2) =o[𝓝 0] fun z : ℂ => z ^ 2 :=
        ((isBigO_const_mul_left_iff ha).1 h2).trans_isLittleO (isLittleO_pow_pow (by norm_num))
      have h4 := (isLittleO_irrefl' (l := 𝓝[≠] (0 : ℂ)) (f' := fun z : ℂ => z ^ 2)
          (Eventually.frequently (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact norm_ne_zero_iff.2 (pow_ne_zero 2 hz)))) (h3.mono nhdsWithin_le_nhds)
      exact h4
    · have h1 : h t = h 0 := by rw [hhq, hqt, mul_zero, hh0]
      have h2 : g (ψ t) = g 0 := by rw [← hφh t ht, h1, hφh 0 b0, hψ.zero]
      have h3 := hcr _ (hψE ht) h2
      exact ht0 (hψ.inj ht b0 (h3.trans hψ.zero.symm))
  -- `|h| → 1` at the boundary
  have hbdry : ∀ r < (1 : ℝ), ∃ s < (1 : ℝ), ∀ t ∈ ball (0 : ℂ) 1, s < ‖t‖ → r < ‖h t‖ := by
    intro r hr1
    have hrb : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
    have c1 : IsCompact (φ '' closedBall 0 r) := (isCompact_closedBall 0 r).image_of_continuousOn
        (hφ.diff.continuousOn.mono hrb)
    have c2 := hpr _ (by rw [← hφ.image]; exact image_mono hrb) c1
    have c3 := c2.image_of_continuousOn (hξ.continuousOn.mono inter_subset_left)
    have hsub : ξ '' (E ∩ g ⁻¹' (φ '' closedBall 0 r)) ⊆ ball 0 1 :=
        by rintro _ ⟨z, hz, rfl⟩; exact hξm hz.1
    obtain ⟨s, hs1, hs2⟩ : ∃ s < (1 : ℝ), ξ '' (E ∩ g ⁻¹' (φ '' closedBall 0 r)) ⊆ closedBall 0 s
        := by
      rcases (ξ '' (E ∩ g ⁻¹' (φ '' closedBall 0 r))).eq_empty_or_nonempty with h3 | h3
      · exact ⟨0, one_pos, by rw [h3]; exact empty_subset _⟩
      · obtain ⟨z, hz, hz'⟩ := c3.exists_isMaxOn h3 continuous_norm.continuousOn
        exact ⟨‖z‖, mem_ball_zero_iff.1 (hsub hz), fun w hw => mem_closedBall_zero_iff.2 (hz' hw)⟩
    refine ⟨s, hs1, fun t ht hst => ?_⟩
    by_contra hle; push Not at hle
    have : t ∈ ξ '' (E ∩ g ⁻¹' (φ '' closedBall 0 r)) :=
      ⟨ψ t, ⟨hψE ht, h t, mem_closedBall_zero_iff.2 hle, hφh t ht⟩, hξl t ht⟩
    exact absurd (mem_closedBall_zero_iff.1 (hs2 this)) (not_le.2 hst)
  have hle : ∀ t ∈ ball (0 : ℂ) 1, ‖q t‖ ≤ 1 := by
    intro t ht
    have ht1 := mem_ball_zero_iff.1 ht
    have hlim : Tendsto (fun r : ℝ => 1 / r ^ 2) (𝓝[<] 1) (𝓝 1) := by
      have h2 : ContinuousAt (fun r : ℝ => r ^ 2) 1 := by fun_prop
      have h3 : (1 : ℝ) ^ 2 ≠ 0 := by norm_num
      have : ContinuousAt (fun r : ℝ => 1 / r ^ 2) 1 := continuousAt_const.div h2 h3
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT ht1] with r hr
    have hr0 : 0 < r := (norm_nonneg t).trans_lt hr.1
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((hqd.mono (closedBall_subset_ball hr.2)).diffContOnCl_ball Subset.rfl) (fun z hz => ?_)
          (subset_closure (mem_ball_zero_iff.2 hr.1))
    rw [frontier_ball _ hr0.ne', mem_sphere_zero_iff_norm] at hz
    have h1 := mem_ball_zero_iff.1 (hhm (mem_ball_zero_iff.2 (hz ▸ hr.2)))
    rw [hhq, norm_mul, norm_pow, hz] at h1
    rw [le_div_iff₀ (by positivity)]; linarith
  have hge : ∀ t ∈ ball (0 : ℂ) 1, 1 ≤ ‖q t‖ := by
    intro t ht
    have ht1 := mem_ball_zero_iff.1 ht
    by_contra hlt; push Not at hlt
    have hq1 := norm_pos_iff.2 (hq0 t ht)
    obtain ⟨r, hr1, hr2⟩ := exists_between hlt
    have hr0 := hq1.trans hr1
    obtain ⟨s, hs1, hs2⟩ := hbdry r hr2
    obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hs1 ht1)
    have hu0 : 0 < u := (norm_nonneg t).trans_lt ((le_max_right _ _).trans_lt hu1)
    have hd : DiffContOnCl ℂ (fun z => (q z)⁻¹) (ball 0 u) := by
      refine DifferentiableOn.diffContOnCl_ball (U := closedBall 0 u) ?_ Subset.rfl
      exact fun z hz => ((hqd z (closedBall_subset_ball hu2 hz)).mono (closedBall_subset_ball
          hu2)).inv (hq0 z (closedBall_subset_ball hu2 hz))
    have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := r⁻¹)
        (fun z hz => by
      rw [frontier_ball _ hu0.ne', mem_sphere_zero_iff_norm] at hz
      have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz ▸ hu2)
      have h1 := hs2 z hzb (by rw [hz]; exact (le_max_left _ _).trans_lt hu1)
      rw [hhq, norm_mul, norm_pow, hz] at h1
      rw [norm_inv]
      refine inv_anti₀ hr0 (h1.le.trans (mul_le_of_le_one_left (norm_nonneg _) ?_))
      exact pow_le_one₀ hu0.le hu2.le) (subset_closure (mem_ball_zero_iff.2 ((le_max_right _
          _).trans_lt hu1)))
    rw [norm_inv] at this
    exact absurd ((inv_le_inv₀ hq1 hr0).1 this) (not_le.2 hr1)
  have hqc : ∀ t ∈ ball (0 : ℂ) 1, q t = q 0 := fun t ht =>
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected hbo hqd b0
      (fun z hz => by simpa using (hle z hz).trans (hge 0 b0)) ht
  have hu : ‖q 0‖ = 1 := le_antisymm (hle 0 b0) (hge 0 b0)
  have hu0 : q 0 ≠ 0 := hq0 0 b0
  have hrot : ∀ s ∈ ball (0 : ℂ) 1, q 0 * s ∈ ball (0 : ℂ) 1 := fun s hs => by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.1 hs
  refine ⟨⟨ψ, fun s => φ (q 0 * s), hψ, ⟨hφ.diff.comp (by fun_prop) hrot, fun s hs t ht he =>
      mul_left_cancel₀ hu0 (hφ.inj (hrot s hs) (hrot t ht) he), ?_, by simp [hφ.zero]⟩,
    fun t ht => ?_⟩, hEc, hEV⟩
  · rw [← hφ.image]
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, hrot s hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(q 0)⁻¹ * s, ?_, by simp only [mul_inv_cancel_left₀ hu0]⟩
      rw [mem_ball_zero_iff, norm_mul, norm_inv, hu, inv_one, one_mul]; exact mem_ball_zero_iff.1 hs
  · rw [← hφh t ht, hhq, hqc t ht, mul_comm]

lemma A_ne {p : ℕ} {c : ℂ} (h : c ∈ Thurston.Xp p) : HC.A p c ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ two_ne_zero) (Finset.prod_ne_zero_iff.2 fun j hj he => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
  have := h.1 0 j (by omega) h2 (show (0 : ℂ) = (f c)^[j] 0 from he.symm)
  omega

/-- **`Pseudo.Adm` gives `HC.Adm`**, by the Riemann mapping theorem. -/
lemma adm_pseudo (hRM : Ident.RiemannMapping) {p : ℕ} (hp : 1 ≤ p) {c : ℂ} {E V : Set ℂ}
    (A : Pseudo.Adm c p E V) : HC.Adm p c E V := by
  refine ⟨ql_of_proper hRM A.disk' A.disk (isBounded_ball.subset A.sub8) A.compact A.sub
      A.zero_mem (Pseudo.f_iter_diff c p).differentiableOn A.image A.proper A.crit
    (A_ne A.mem_Xp) (HC.iter_expand hp c), A.sub8, A.zp_mem, fun i hi j hj hij => ?_,
        fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 hj
    exact A.disj' i j h1 h2 h3 h4 hij
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi; exact A.disj i h1 h2
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi; exact A.images8 i h1 h2

/-! ## 4. The two forms of the path classes -/

lemma cp_eq (p : ℕ) : HC.Cp p = Thurston.PathSpace p := by
  ext q
  have hX : q.1 ∈ HC.Xp p ↔ q.1 ∈ Thurston.Xp p := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i j hi hj h => ?_, fun i h3 h4 => h2 i (Finset.mem_Ico.2 ⟨h3, h4⟩)⟩
      by_contra hij
      exact h1 i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) hij h
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi j hj hij h => hij (h1 i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
          h), fun i hi => ?_⟩
      obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 hi; exact h2 i h3 h4
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨hX.1 h1, h2, h3, fun t i h5 h6 => h4 i (Finset.mem_Ico.2 ⟨h5, h6⟩) t⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨hX.2 h1, h2, h3, fun i hi t => ?_⟩
    obtain ⟨h5, h6⟩ := Finset.mem_Ico.1 hi; exact h4 t i h5 h6

/-- **`Linked` and `ClassIn` agree** at a center `a`. -/
lemma linked_iff {p : ℕ} {c a : ℂ} {V : Set ℂ} (ha : a ∈ Thurston.Xp p) (h0 : Thurston.z a p = 0)
    : HC.Linked p c V a ↔ Pseudo.ClassIn c p V a := by
  constructor
  · rintro ⟨γ, h1, h2, h3, h4⟩
    rw [cp_eq] at h4
    refine ⟨ha, h0, ⟨(c, γ), h4.source_mem⟩, rfl, h1, (Thurston.mem_component_iff _ _).2 ?_⟩
    exact (joinedIn_iff_joined h4.source_mem h4.target_mem).1 h4 |>.symm
  · rintro ⟨ha, h0, q, rfl, h1, h2⟩
    have h3 := ((Thurston.mem_component_iff _ _).1 h2).symm
    refine ⟨q.val.2, h1, q.property.2.1, q.property.2.2.1, ?_⟩
    rw [cp_eq]
    exact (joinedIn_iff_joined q.property (Thurston.constPath ha h0).property).2 h3

/-! ## 5. The bounds -/

/-- `θ = 1 - e^{-2π/m₀}/8` of [Jas26a, Section 8.1]. -/
noncomputable def th (m₀ : ℝ) : ℝ := 1 - Real.exp (-(2 * Real.pi / m₀)) / 8

lemma th_lt (m₀ : ℝ) : th m₀ < 1 := by unfold th; linarith [Real.exp_pos (-(2 * Real.pi / m₀))]

lemma th_ge {m₀ : ℝ} (h : 0 < m₀) : 7 / 8 ≤ th m₀ := by
  have : Real.exp (-(2 * Real.pi / m₀)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  unfold th; linarith

/-- The modulus bound is a conformal invariant, for the Riemann map of the disk. -/
lemma modGE_unif {V L : Set ℂ} {φ χ : ℂ → ℂ} {z₁ : ℂ} (hφ : Unif φ V z₁) (hV : Bornology.IsBounded
    V) (hχ : DifferentiableOn ℂ χ V) (hm : MapsTo χ V (ball 0 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, χ (φ z) = z) (hr : ∀ w ∈ V, φ (χ w) = w) (hL : L ⊆ V) {μ : ℝ}
        (h : Funnel.ModGE V L μ) :
    Funnel.ModGE (ball 0 1) (χ '' L) μ := by
  have hVo : IsOpen V := HC.isOpen_unif hφ
  have hχi : InjOn χ V := fun x hx y hy he => by rw [← hr x hx, he, hr y hy]
  obtain ⟨E, hE, hsep⟩ := h
  have hEV : ∀ z ∈ Funnel.S μ, E z ∈ V := fun z hz => (hE.maps hz).1
  refine ⟨fun z => χ (E z), ⟨hχ.comp hE.diff hEV, fun z hz => by rw [hE.period z hz],
      fun z hz w hw he => hE.inj z hz w hw (hχi (hEV z hz) (hEV w hw) he),
    fun z hz => ⟨hm (hEV z hz), ?_⟩⟩, fun y hy => ?_⟩
  · rintro ⟨x, hx, he⟩
    exact (hE.maps hz).2 (hχi (hL hx) (hEV z hz) he ▸ hx)
  · rintro _ ⟨a, ha, rfl⟩ b hb hbC
    -- the circle
    set γ := Funnel.lvl E y with hγ
    have hS : ∀ z : ℂ, z.im = y → z ∈ Funnel.S μ := fun z hz => by
      change z.im ∈ Ioo 0 μ; rw [hz]; exact hy
    have hγV : γ ⊆ V := by rintro _ ⟨z, hz, rfl⟩; exact hEV z (hS z hz)
    have hγL : ∀ x ∈ γ, x ∉ L := by rintro _ ⟨z, hz, rfl⟩; exact (hE.maps (hS z hz)).2
    have hγc : IsCompact γ := by
      have h1 : γ = (fun t : ℝ => E (t + y * Complex.I)) '' Icc 0 1 := by
        have hz : ∀ (n : ℕ) (z : ℂ), z.im = y → E (z + n) = E z := fun n => by
          induction n with
          | zero => intro z _; simp
          | succ n ih => intro z hz; rw [Nat.cast_succ, ← add_assoc, hE.period _ (hS _ (by simp
              [hz])), ih z hz]
        have hzi : ∀ (n : ℤ) (z : ℂ), z.im = y → E (z + n) = E z := fun n z h => by
          obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
          · exact_mod_cast hz k z h
          · have := hz k (z + ((-(k : ℤ) : ℤ) : ℂ)) (by simp [h])
            rw [← this]; congr 1; push_cast; ring
        ext x
        constructor
        · rintro ⟨z, h, rfl⟩
          refine ⟨Int.fract z.re, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
          change E _ = _
          rw [← hzi ⌊z.re⌋ _ (by simp)]
          congr 1
          apply Complex.ext
          · simp [Int.fract_add_floor]
          · simpa using h.symm
        · rintro ⟨t, -, rfl⟩; exact ⟨_, by simp, rfl⟩
      rw [h1]
      refine isCompact_Icc.image_of_continuousOn (hE.diff.continuousOn.comp (by fun_prop)
          fun t _ => hS _ (by simp))
    have hγo : IsOpen γᶜ := hγc.isClosed.isOpen_compl
    set D := connectedComponentIn γᶜ a with hD
    have hDV : D ⊆ V := fun x hx => by by_contra h; exact hsep y hy a ha x h hx
    have haD : a ∈ D := mem_connectedComponentIn fun h => hγL a h ha
    have hDc : IsCompact (D ∪ γ) := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ (hV.subset (union_subset hDV hγV))
      refine isClosed_of_closure_subset ?_
      rw [closure_union, hγc.isClosed.closure_eq]
      exact union_subset (Pseudo.closure_comp hγc.isClosed a) subset_union_right
    have hlv : Funnel.lvl (fun z => χ (E z)) y = χ '' γ := by rw [hγ, Funnel.lvl, Funnel.lvl,
        image_image]
    rw [hlv] at hbC
    have hχD : IsOpen (χ '' D) := by
      have : χ '' D = ball 0 1 ∩ φ ⁻¹' D := by
        ext t
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨hm (hDV hx), by rw [mem_preimage, hr x (hDV hx)]; exact hx⟩
        · rintro ⟨ht, h⟩; exact ⟨φ t, h, hl t ht⟩
      rw [this]
      exact hφ.diff.continuousOn.isOpen_inter_preimage isOpen_ball hγo.connectedComponentIn
    have hcl : IsClosed (χ '' (D ∪ γ)) := (hDc.image_of_continuousOn (hχ.continuousOn.mono
        (union_subset hDV hγV))).isClosed
    have hsub : connectedComponentIn (χ '' γ)ᶜ (χ a) ⊆ χ '' D := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hχD
        ⟨χ a, mem_connectedComponentIn ?_, ⟨a, haD, rfl⟩⟩ fun t ht => ?_
      · rintro ⟨x, hx, he⟩; exact hγL x hx (hχi (hγV hx) (hL ha) he ▸ ha)
      · have h1 := closure_minimal (image_mono subset_union_left) hcl ht.1
        rw [image_union] at h1
        exact h1.resolve_right (connectedComponentIn_subset _ _ ht.2)
    obtain ⟨x, hx, rfl⟩ := hsub hbC
    exact hb (hm (hDV hx))

/-- [Jas26a, Section 8.1]: "The source also stays well inside the target", from [Jas26a, Lemma
6.5]. -/
lemma well {E V : Set ℂ} {φ : ℂ → ℂ} {z₁ : ℂ} {m₀ : ℝ} (hm₀ : 0 < m₀) (hφ : Unif φ V z₁)
    (hV : Bornology.IsBounded V) (hE : IsConnected E) (hEV : closure E ⊆ V)
    (hz : z₁ ∈ E) (h : Funnel.ModGE V (closure E) m₀) : E ⊆ φ '' closedBall 0 (th m₀) := by
  obtain ⟨χ, hχ, hm, hl, hr⟩ := hφ.exists_inv
  have h1 := modGE_unif hφ hV hχ hm hl hr hEV h
  set K' := χ '' closure E with hK'
  have hK'b : K' ⊆ ball 0 1 := by rintro _ ⟨z, hz, rfl⟩; exact hm (hEV hz)
  have hK'c : IsPreconnected K' := hE.closure.isPreconnected.image _ (hχ.continuousOn.mono hEV)
  have h0 : (0 : ℂ) ∈ K' := ⟨z₁, subset_closure hz, by rw [← hφ.zero, hl 0 (mem_ball_self one_pos)]⟩
  intro z hz
  have hzV := hEV (subset_closure hz)
  have hxK : χ z ∈ K' := ⟨z, subset_closure hz, rfl⟩
  refine ⟨χ z, mem_closedBall_zero_iff.2 ?_, hr z hzV⟩
  by_cases h2 : ‖χ z‖ ≤ 1 / 2
  · linarith [th_ge hm₀]
  push Not at h2
  have hx0 : 0 < ‖χ z‖ := by linarith
  have hx1 := mem_ball_zero_iff.1 (hm hzV)
  have hd : 1 / 2 ≤ diam K' := by
    have := dist_le_diam_of_mem (isBounded_ball.subset hK'b) hxK h0
    rw [dist_zero_right] at this; linarith
  set y : ℂ := ((‖χ z‖⁻¹ : ℝ) : ℂ) * χ z with hy
  have hyn : ‖y‖ = 1 := by rw [hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
      positivity), inv_mul_cancel₀ hx0.ne']
  have h3 := Funnel.circle_estimate isBounded_ball hK'b hK'c hm₀ h1 hxK (y := y)
      (by rw [mem_ball_zero_iff, hyn]; exact lt_irrefl _)
  have h4 : ‖y - χ z‖ = 1 - ‖χ z‖ := by
    have : y - χ z = ((‖χ z‖⁻¹ - 1 : ℝ) : ℂ) * χ z := by rw [hy]; push_cast; ring
    have h5 : 1 ≤ ‖χ z‖⁻¹ := (one_le_inv₀ hx0).2 hx1.le
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), sub_mul,
        inv_mul_cancel₀ hx0.ne', one_mul]
  rw [h4] at h3
  have h6 := Real.exp_pos (-(2 * Real.pi / m₀))
  unfold th
  nlinarith

/-- **From `Recovered` to `Bd`**: the bounds of Proposition 6.1 in the form used in Section 8. -/
lemma bd_of_recovered {c : ℂ} {p : ℕ} {K₀ V V' : Set ℂ} {m₀ b Ds : ℝ} (hm₀ : 0 < m₀)
    (R : Funnel.Recovered c p K₀ m₀ b Ds V V')
    (A : HC.Adm p c V' V) (hK : IsCompact K₀) (hnt : K₀.Nontrivial) : HC.Bd b Ds (th m₀)
        ((f c)^[p] 0) K₀ V' V := by
  have hVb : Bornology.IsBounded V := isBounded_ball.subset R.sub8
  refine ⟨diam_pos hnt hK.isBounded, fun k hk x hx => R.nbhd ((infDist_le_dist_of_mem hk).trans
      (mem_closedBall.1 hx)),
    fun x hx x' hx' => (dist_le_diam_of_mem hVb hx hx').trans R.diam_le, ?_⟩
  obtain ⟨⟨ψ, φ, h1, h2, -⟩, -⟩ := A.ql
  exact ⟨φ, h2, well hm₀ h2 hVb R.disk'.2.1 R.sub A.zp R.mod_ge⟩

/-! ## 6. Case (a) of Section 8.1: `F = f_c`, `φ = id` -/

/-- The small filled Julia set is not a point: if `0` is periodic, it contains a neighborhood of
`0`. -/
lemma nontrivial_K {c : ℂ} {p : ℕ} (hp : 1 ≤ p) {E V : Set ℂ} (A : HC.Adm p c E V)
    (h0 : 0 ∈ HC.Kf (f c)^[p] E) : (HC.Kf (f c)^[p] E).Nontrivial := by
  by_cases hz : (f c)^[p] 0 = 0
  · have hd := (Pseudo.f_iter_diff c p 0).hasDerivAt
    have hd0 : deriv (f c)^[p] 0 = 0 := by
      have h1 : HasDerivAt (fun w => (f c)^[p] (-w)) (deriv (f c)^[p] 0 * -1) 0 :=
        HasDerivAt.comp (0 : ℂ) (h₂ := (f c)^[p]) (by simpa using hd) (hasDerivAt_neg 0)
      have h2 : (fun w => (f c)^[p] (-w)) = (f c)^[p] := funext fun w => Pseudo.f_iter_even c w hp
      rw [h2] at h1
      have := hd.unique h1
      linear_combination (1 / 2 : ℂ) * this
    rw [hd0, hasDerivAt_iff_isLittleO] at hd
    have h1 := hd.def one_pos
    simp only [hz, sub_zero, smul_zero, one_mul] at h1
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (A.ql.isOpen.mem_nhds
        A.ql.zero_mem))
    have h3 : ∀ n, ∀ w ∈ ball (0 : ℂ) ε, ((f c)^[p])^[n] w ∈ ball (0 : ℂ) ε := fun n => by
      induction n with
      | zero => exact fun w hw => hw
      | succ n ih =>
        intro w hw
        rw [Function.iterate_succ_apply]
        exact ih _ (mem_ball_zero_iff.2 ((h2 w hw).1.trans_lt (mem_ball_zero_iff.1 hw)))
    refine ⟨0, h0, ((ε / 2 : ℝ) : ℂ), fun n => (h2 _ (h3 n _ ?_)).2, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · exact_mod_cast (half_pos hε).ne
  · exact ⟨0, h0, _, HC.Kf_maps h0, Ne.symm hz⟩

/-- the source of the planar pair `f_c : f_c⁻¹(D₈) → D₈` -/
lemma small_of {c w : ℂ} (hc : ‖c‖ < 4) (h : ‖f c w‖ < 8) : ‖w‖ ≤ 9 / 2 := by
  have h1 : ‖w‖ ^ 2 < 12 := by
    have : w ^ 2 = f c w - c := by change _ = (w ^ 2 + c) - c; ring
    rw [← norm_pow, this]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  nlinarith [norm_nonneg w]
/-- **The hypotheses of Proposition 6.1 for `f_c`** ([Jas26a, Section 8.1 (a)]), for an admissible
pair with connected filled Julia set whose class lies in the component of the constant class
at `a`. The marking comes from Lemma 7.5 with `φ = id`; the paper refers to Section 2.4 ([Kah06,
Lemma 4.1]) for it. -/
theorem planarPair_id (hDC : Pseudo.DiskChart) (hCF : Pseudo.CollapseFact) {c a : ℂ} {p : ℕ}
    (hp2 : 2 ≤ p) (hc : ‖c‖ < 4) {E V : Set ℂ} (A' : HC.Adm p c E V)
    (hK0 : 0 ∈ HC.Kf (f c)^[p] E) (hKc : IsConnected (HC.Kf (f c)^[p] E)) (hcl : Pseudo.ClassIn c
        p V a) {D : ℕ → Set ℂ} (hD : Pseudo.Basin a p D) :
    Pseudo.PlanarPair c (Homeomorph.refl ℂ) p 1 0 fun i => (f c)^[i] '' HC.Kf (f c)^[p] E := by
  have hp : 0 < p := by omega
  have A := adm_hc A'
  have H := quadLike_of_ql A'.ql (isBounded_ball.subset A'.sub) hKc
  set K₀ := HC.Kf (f c)^[p] E with hK₀
  set Kc : ℕ → Set ℂ := fun i => (f c)^[i] '' K₀ with hKcd
  have hKc0 : Kc 0 = K₀ := by simp [hKcd]
  have hEV := A.sub'
  have hK₀E : K₀ ⊆ E := H.sub_U
  have hs : ∀ w ∈ K₀, -w ∈ K₀ := fun w hw =>
    H.pull (A.symm hp w (hK₀E hw)) (by rw [Pseudo.f_iter_even c w hp]; exact H.maps hw)
  have hfc : Continuous (f c) := (Pseudo.f_iter_diff c 1).continuous
  have hKi : ∀ i, Kc i ⊆ (f c)^[i] '' E := fun i => image_mono hK₀E
  have hcyc : Kc p = Kc 0 := by rw [hKc0]; exact H.image_K
  have hstep : ∀ i, f c '' Kc i = Kc (i + 1) := fun i => by simp only [hKcd,
      Function.iterate_succ', image_comp]
  have hstepn : ∀ n i, (f c)^[n] '' Kc i = Kc (n + i) := fun n i => by simp only [hKcd,
      Function.iterate_add, image_comp]
  have hKcomp : ∀ i, IsCompact (Kc i) := fun i => H.isCompact_K.image (hfc.iterate i)
  have hnt : K₀.Nontrivial := nontrivial_K hp A' hK0
  have hfull : ∀ i < p, IsPreconnected (Kc i)ᶜ := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [hKc0]; exact H.full
    · obtain ⟨β, R, π, σ, col⟩ := hCF K₀ V 0 H.isCompact_K hKc H.full hK0 A.disk.1 (hK₀E.trans hEV)
      set X := (f c)^[i] '' E with hX
      have hXo : IsOpen X := Pseudo.isOpenMap_iter c i _ A.disk'.1
      have hinj := A.injOn h1 hi
      have hcont : Continuous (f c)^[p - i] := (Pseudo.f_iter_diff c (p - i)).continuous
      have himgX : (f c)^[p - i] '' X = V := by
        rw [hX, ← image_comp, ← Function.iterate_add, Nat.sub_add_cancel hi.le]; exact A.image
      set k := Function.invFunOn (f c)^[p - i] X with hk
      have k1 : ∀ v ∈ V, k v ∈ X ∧ (f c)^[p - i] (k v) = v := fun v hv => by
        rw [← himgX] at hv
        exact ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
      have k2 : ContinuousOn k V := by
        rw [_root_.continuousOn_iff']
        intro O hO
        refine ⟨(f c)^[p - i] '' (O ∩ X), Pseudo.isOpenMap_iter c _ _ (hO.inter hXo), ?_⟩
        ext v
        constructor
        · rintro ⟨h3, h4⟩; exact ⟨⟨k v, ⟨h3, (k1 v h4).1⟩, (k1 v h4).2⟩, h4⟩
        · rintro ⟨⟨x, ⟨h3, h4⟩, rfl⟩, h5⟩
          refine ⟨?_, h5⟩
          rw [mem_preimage, hinj (k1 _ h5).1 h4 (k1 _ h5).2]; exact h3
      have hKiX := hKi i
      have hback : ∀ x ∈ X, (f c)^[p - i] x ∈ K₀ ↔ x ∈ Kc i := fun x hx => by
        have h3 : (f c)^[p - i] '' Kc i = K₀ := by rw [hstepn, Nat.sub_add_cancel hi.le, hcyc, hKc0]
        constructor
        · intro h4
          rw [← h3] at h4
          obtain ⟨y, hy, h5⟩ := h4
          rw [← hinj (hKiX hy) hx h5]; exact hy
        · intro h4
          rw [← h3]; exact ⟨x, h4, rfl⟩
      refine Pseudo.compl_preconn (W := X ∩ (f c)^[p - i] ⁻¹' β.target) (hKcomp i).isClosed
          ((hKc.nonempty).image _) (hXo.inter (β.open_target.preimage hcont))
        (fun x hx => ⟨hKiX hx, col.sub ((hback x (hKiX hx)).2 hx)⟩) ?_
      have : (X ∩ (f c)^[p - i] ⁻¹' β.target) \ Kc i = k '' (β.target \ K₀) := by
        ext x
        constructor
        · rintro ⟨⟨h3, h4⟩, h5⟩
          exact ⟨(f c)^[p - i] x, ⟨h4, fun h => h5 ((hback x h3).1 h)⟩, hinj (k1 _ (col.target
              h4)).1 h3 (k1 _ (col.target h4)).2⟩
        · rintro ⟨v, ⟨h3, h4⟩, rfl⟩
          have h5 := k1 v (col.target h3)
          exact ⟨⟨h5.1, by rw [mem_preimage, h5.2]; exact h3⟩, fun h => h4 (h5.2 ▸ (hback _
              h5.1).2 h)⟩
      rw [this]
      exact col.collar.image _ (k2.mono fun v hv => col.target hv.1)
  have hdisj : ∀ i < p, ∀ j < p, i < j → Disjoint (Kc i) (Kc j) := by
    intro i hi j hj hij
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [hKc0]
      exact ((A.disj j (by omega) hj).mono (hKi j) (hK₀E.trans hEV)).symm
    · exact (A.disj' i j h1 hi (by omega) hj hij.ne).mono (hKi i) (hKi j)
  have hprim : Pseudo.PrimCyc (fun w => f c (Homeomorph.refl ℂ w)) p Kc := by
    refine ⟨fun i _ => hKcomp i, fun i _ => hKc.image _ (hfc.iterate i).continuousOn, hfull,
        fun i hi => ?_, fun i hi j hj hij => ?_, fun i _ => hstep i, hcyc, ?_, fun i h1 h2 => ?_,
      hKc0 ▸ hK0, fun i hi w hw => (Pseudo.f_iter_diff c 1).analyticAt w⟩
    · have h3 : (f c)^[p - i] '' Kc i = K₀ := by rw [hstepn, Nat.sub_add_cancel hi.le, hcyc, hKc0]
      exact Set.nontrivial_of_image (f c)^[p - i] _ (h3 ▸ hnt)
    · rcases lt_or_gt_of_ne hij with h | h
      · exact hdisj i hi j hj h
      · exact (hdisj j hj i hi h).symm
    · rw [hKc0]
      ext w
      constructor
      · rintro ⟨ζ, h, h1⟩
        change f c ζ = f c w at h1
        unfold f at h1
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel h1) with h2 | h2
        · exact h2 ▸ h
        · have h3 : w = -ζ := by rw [h2, neg_neg]
          rw [h3]; exact hs ζ h
      · exact fun h => ⟨w, h, rfl⟩
    · intro x hx y hy h
      refine A.injOn h1 h2 (hKi i hx) (hKi i hy) ?_
      obtain ⟨n, hn⟩ : ∃ n, p - i = n + 1 := ⟨p - i - 1, by omega⟩
      change f c x = f c y at h
      rw [hn, Function.iterate_succ_apply, Function.iterate_succ_apply, h]
  have hK8 : ∀ i ≤ p, ∀ w ∈ Kc i, ‖w‖ < 8 := by
    intro i hi w hw
    rw [← mem_ball_zero_iff]
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [hKc0] at hw; exact A.sub8 (hEV (hK₀E hw))
    · rcases hi.lt_or_eq with h2 | rfl
      · exact A.images8 i h1 h2 (hKi i hw)
      · rw [hcyc, hKc0] at hw; exact A.sub8 (hEV (hK₀E hw))
  obtain ⟨ha, h0a, -⟩ := id hcl
  obtain ⟨h, h', hM⟩ := Pseudo.lemma_7_5 hDC hCF hp A hcl (φ := Homeomorph.refl ℂ)
      rfl isCompact_empty (empty_subset _) (fun w _ => rfl) hprim (by rw [hKc0]; exact hK₀E) hD
  refine ⟨hc, contDiff_id, contDiff_id, rfl, analyticAt_id, ?_, hprim, fun i hi w hw => ?_, ?_,
      ⟨a, D, h, h', ha, h0a, hD, hM⟩, fun w hw => absurd rfl hw⟩
  · refine (closure_minimal (fun w hw => ?_) (isClosed_closedBall (x := (0 : ℂ)) (ε :=
      9 / 2))).trans (closedBall_subset_ball (by norm_num))
    rw [mem_closedBall_zero_iff]; exact small_of hc (by simpa using hw)
  · rw [mem_ball_zero_iff]
    exact (small_of hc (hK8 (i + 1) hi _ (hstep i ▸ ⟨w, hw, rfl⟩))).trans_lt (by norm_num)
  · intro m _ w _
    classical
    have h1 := Pseudo.dil_iter (c := c) (φ := Homeomorph.refl ℂ) (κ := 1) differentiable_id (fun v
        => by
      have : fderiv ℝ (Homeomorph.refl ℂ : ℂ → ℂ) v = ContinuousLinearMap.id ℝ ℂ := fderiv_id
      rw [this]; exact Pseudo.QR_one) (E := univ) (fun v hv => absurd (mem_univ v) hv) w m
    rwa [one_pow] at h1

/-! ## 7. The accepted facts about the copies -/

/-- **[McM94, Theorem 7.1]**: any two quadratic-like restrictions of `f_c^p` with critical point
`0` and connected filled Julia set have the same filled Julia set. PROVED (`McL.mcM71`). Unlike
`HC.McM511` the two sources need not be nested. -/
def McM71 : Prop :=
  ∀ (p : ℕ) (c : ℂ) (E V E' V' : Set ℂ), 1 ≤ p → HC.QL (f c)^[p] E V → HC.QL (f c)^[p]
      E' V' → 0 ∈ HC.Kf (f c)^[p] E → IsConnected (HC.Kf (f c)^[p] E) →
    0 ∈ HC.Kf (f c)^[p] E' → HC.Kf (f c)^[p] E = HC.Kf (f c)^[p] E'

/-- **The tuning maps are the inverses of the straightening** [Lyu99, Sections 5.1, 5.2], [DH85]:
at `c = τ(y)`, `τ` the tuning map of a primitive copy of period `p`, `f_c^p` has a quadratic-like
restriction of class `y`, at the root too, and its filled Julia set is the small one, `𝒦`.
ACCEPTED (definition of the tuning map). No disjointness and no bounds are asserted.
PROVED where used (`small_tuning`); the labels give the origin. -/
def TuningClass (T : TuningData) (𝒦 : List T.P → M → Set ℂ) : Prop :=
  ∀ w i, ¬ T.satellite i → ∀ y : M, ∃ E V, HC.QL (f (HC.pt T w i y))^[HC.per T w i]
      E V ∧ HC.Cls y (f (HC.pt T w i y))^[HC.per T w i] E ∧
    HC.Kf (f (HC.pt T w i y))^[HC.per T w i] E = 𝒦 (w ++ [i]) y

/-- **The centers of the primitive copies.** ALL FIELDS ARE PROVED where used
(`BasinDisj.centerFacts`), with the citations at the structures:
* `model`, `star`: the superattracting polynomial `f_a`, its internal rays (`Prim.Model`) and the
  sectors at its repelling points (`Prim.StarFacts`), [Jas26a, Appendix A.3] cites them;
* `basin`: the closed immediate basins are disjoint closed Jordan domains permuted by `f_a`
  [Kah06, Section 4.1]. -/
structure CenterFacts (T : TuningData) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  model : ∀ w i, ¬ T.satellite i → ∃ φ, Prim.Model (HC.cen T w i) (HC.per T w i) φ
  star : ∀ w i, ¬ T.satellite i → Prim.StarFacts R (HC.cen T w i)
  basin : ∀ w i, ¬ T.satellite i → ∃ D, Pseudo.Basin (HC.cen T w i) (HC.per T w i) D

/-- **Annular covers in the conformal case** `F = f_c`, `φ = id`. PROVED (`CoverFacts.coverConf`;
uniformization, annular covers and lifts of covering maps, as `Pseudo.CoverFact`). Here all lifts
are holomorphic, so
the change of structure is a rotation of the cylinder: `Q = Rot`, dilatation `1`. It is separate
from `CoverFact`, since `CoverFact Rot` is false for a `φ` that is not holomorphic. -/
def CoverConf : Prop :=
  ∀ (c : ℂ) (p : ℕ) (K : ℕ → Set ℂ), Pseudo.PlanarPair c (Homeomorph.refl ℂ) p 1 0 K → 2 ≤ p → ∃
      (h : ℕ → ℝ) (P χ J : ℕ → ℂ → ℂ) (m : ℕ → ℝ),
    Funnel.Funnels (f c) (f c ⁻¹' ball 0 8) (ball 0 8) p K h P ∧ Funnel.Pull Funnel.Rot (f c)
        (f c ⁻¹' ball 0 8) p h P 1 χ J m

/-! ## 8. Assembly -/

lemma Kf_pull_eq {g : ℂ → ℂ} {E : Set ℂ} : HC.Kf g (E ∩ g ⁻¹' E) = HC.Kf g E :=
  Subset.antisymm (fun _ hz n => (hz n).1) fun z hz n => ⟨hz n, by
    have := hz (n + 1); rwa [Function.iterate_succ_apply'] at this⟩

section copy
variable {T : TuningData} {𝒦 : List T.P → M → Set ℂ} {R : ℂ → ℝ → ℝ → ℂ} {w : List T.P} {i : T.P}

lemma pt_norm (y : M) : ‖HC.pt T w i y‖ < 4 := by
  have := M_subset (T.comp (w ++ [i]) y).property
  rw [mem_closedBall_zero_iff] at this
  exact this.trans_lt (by norm_num)

/-- **A small admissible pair at every parameter of a primitive copy**: the renormalization
restricted near the small filled Julia sets, which are disjoint by Lemma 5.1. -/
lemma exists_adm [T.Quarter] (M71 : McM71) (S : Prim.SmallJuliaSets T 𝒦) (hT : TuningClass T 𝒦)
    (hi : ¬ T.satellite i) (hp : 1 ≤ HC.per T w i) (y : M) :
    ∃ E V, HC.Adm (HC.per T w i) (HC.pt T w i y) E V ∧ HC.Cls y (f (HC.pt T w i y))^[HC.per T w i]
        E ∧
      HC.Kf (f (HC.pt T w i y))^[HC.per T w i] E = 𝒦 (w ++ [i]) y := by
  obtain ⟨E₁, V₁, h1, h2, h3⟩ := hT w i hi y
  have h5 := Prim.lemma_5_1 S (w := w) hi y
  change ∀ j < HC.per T w i, ∀ k < HC.per T w i, j ≠ k → Disjoint ((f (HC.pt T w i y))^[j] '' _)
      ((f (HC.pt T w i y))^[k] '' _) at h5
  have hc4 := pt_norm (T := T) (w := w) (i := i) y
  set p := HC.per T w i
  set c := HC.pt T w i y
  rw [← h3] at h5
  set K := HC.Kf (f c)^[p] E₁ with hK
  have hcont : ∀ n, Continuous (f c)^[n] := fun n => (Pseudo.f_iter_diff c n).continuous
  have hKc : IsCompact K := h1.isCompact_Kf
  -- the small sets lie in `D₈`: a bounded orbit stays in `D₈`
  have hK8 : ∀ n, ∀ x ∈ K, (f c)^[n] x ∈ ball (0 : ℂ) 8 := by
    intro n x hx
    by_contra hn
    rw [mem_ball_zero_iff, not_lt] at hn
    -- the orbit of `x` is bounded
    have hb : Bornology.IsBounded (⋃ r ∈ Iio p, (f c)^[r] '' K) :=
      (Bornology.isBounded_biUnion (finite_Iio p)).2 fun r _ => (hKc.image (hcont r)).isBounded
    have hKn : ∀ m, ∀ x ∈ K, ((f c)^[p])^[m] x ∈ K := fun m => by
      induction m with
      | zero => exact fun x hx => hx
      | succ m ih => intro x hx; rw [Function.iterate_succ_apply]; exact ih _ (HC.Kf_maps hx)
    have horb : ∀ m, (f c)^[m] x ∈ ⋃ r ∈ Iio p, (f c)^[r] '' K := fun m => by
      refine mem_iUnion₂.2 ⟨m % p, Nat.mod_lt _ hp, ((f c)^[p])^[m / p] x, hKn _ x hx, ?_⟩
      rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]
    obtain ⟨B, hB⟩ := hb.subset_closedBall 0
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
    have h6 : ∀ k, 8 * 2 ^ k ≤ ‖(f c)^[k] ((f c)^[n] x)‖ := fun k => by
      induction k with
      | zero => simpa using hn
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        set u := (f c)^[k] ((f c)^[n] x)
        have h7 : ‖u‖ ^ 2 - ‖c‖ ≤ ‖f c u‖ := by
          have := norm_sub_le (f c u) c
          rw [show f c u - c = u ^ 2 by unfold f; ring, norm_pow] at this; linarith
        have h8 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        rw [pow_succ]; nlinarith
    have h9 := mem_closedBall_zero_iff.1 (hB (horb (k + n)))
    rw [Function.iterate_add_apply] at h9
    have h10 : (0 : ℝ) < 2 ^ k := by positivity
    linarith [h6 k]
  obtain ⟨O, hO1, hO2⟩ := Pseudo.exists_disj_nhds (p := p) (K := fun j => (f c)^[j] '' K)
      (fun j _ => hKc.image (hcont j)) h5
  set N : Set ℂ := ⋂ j ∈ Iio p, (f c)^[j] ⁻¹' (O j ∩ ball 0 8) with hN
  have hNo : IsOpen N := (finite_Iio p).isOpen_biInter fun j hj => ((hO1 j hj).1.inter
      isOpen_ball).preimage (hcont j)
  have hKN : K ⊆ N := fun x hx => mem_iInter₂.2 fun j hj => ⟨(hO1 j hj).2 ⟨x, hx, rfl⟩, hK8 j x hx⟩
  obtain ⟨B, W, k1, k2, k3⟩ := h1.deep h2.1 hNo hKN
  have hB0 : 0 ∈ HC.Kf (f c)^[p] B := by
    intro n
    refine k3 ?_
    induction n with
    | zero => exact h2.1
    | succ n ih => rw [Function.iterate_succ_apply']; exact HC.Kf_maps ih
  have hBK : HC.Kf (f c)^[p] B = K := (M71 p c E₁ V₁ B W hp h1 k1 h2.1 h2.2.1 hB0).symm
  have k4 := k1.pull (hB0 1)
  have hEB : B ∩ (f c)^[p] ⁻¹' B ⊆ B := inter_subset_left
  have hBN : B ⊆ N := subset_closure.trans (k2.trans inter_subset_left)
  have hEK : HC.Kf (f c)^[p] (B ∩ (f c)^[p] ⁻¹' B) = K := Kf_pull_eq.trans hBK
  have hj : ∀ j < p, ∀ x ∈ B, (f c)^[j] x ∈ O j ∩ ball 0 8 := fun j hj x hx => mem_iInter₂.1 (hBN
      hx) j hj
  refine ⟨_, B, ⟨k4, fun x hx => (hj 0 hp x hx).2, ?_, fun j h6 k h7 hjk => ?_, fun j h6 => ?_,
      fun j h6 => ?_⟩, ?_, hEK.trans h3⟩
  · exact HC.Kf_subset (HC.Kf_maps (hEK.symm ▸ h2.1))
  · have h8 := (Finset.mem_Ico.1 h6).2; have h9 := (Finset.mem_Ico.1 h7).2
    refine (hO2 j h8 k h9 hjk).mono ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact (hj j h8 x hx.1).1
    · rintro _ ⟨x, hx, rfl⟩; exact (hj k h9 x hx.1).1
  · obtain ⟨h7, h8⟩ := Finset.mem_Ico.1 h6
    refine (hO2 j h8 0 hp (by omega)).mono ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact (hj j h8 x hx.1).1
    · intro x hx; exact (hj 0 hp x hx).1
  · rintro _ ⟨x, hx, rfl⟩; exact (hj j (Finset.mem_Ico.1 h6).2 x hx.1).2
  · exact h2.transfer hEK h1.isOpen HC.Kf_subset fun _ _ => rfl

/-- **Lemma 7.2 for the disks of Section 8**, in the form `Linked`. -/
lemma linked_copy [T.Quarter] (hDC : Pseudo.DiskChart) (hCF : Pseudo.CollapseFact)
    (hJ : Prim.JordanFact) (hAF : Prim.ArcFact) (hM : IsPreconnected M) (F : SizeFacts T)
    (S : Prim.SmallJuliaSets T 𝒦) (hR : Pseudo.Rays R) (hC : CenterFacts T R) (hi : ¬ T.satellite
        i) (y : M) {V : Set ℂ} (hV : Funnel.IsDisk V) (hVb : Bornology.IsBounded V)
    (hKV : 𝒦 (w ++ [i]) y ⊆ V) (hm : ∀ j, 1 ≤ j → j < HC.per T w i → Thurston.z (HC.pt T w i y)
        j ∉ V) :
    Pseudo.ClassIn (HC.pt T w i y) (HC.per T w i) V (HC.cen T w i) := by
  obtain ⟨φ, hφ⟩ := hC.model w i hi
  obtain ⟨D, hD⟩ := hC.basin w i hi
  obtain ⟨Θ, hΘ, hA3⟩ := Prim.exists_graph hJ hAF hφ hD hR (hC.star w i hi)
  have SC := Prim.smallCopy S hM hi (F.center_per (w ++ [i]))
  refine Pseudo.classIn_of_copy hDC hCF SC hR hΘ hA3 ⟨_, ⟨y, rfl⟩, rfl⟩ hV hVb ?_ hm
  rw [Prim.Kof_eq]; exact hKV

lemma cen_Xp [T.Quarter] (hM : IsPreconnected M) (F : SizeFacts T) (S : Prim.SmallJuliaSets T 𝒦)
    (hi : ¬ T.satellite i) :
    HC.cen T w i ∈ Thurston.Xp (HC.per T w i) ∧ Thurston.z (HC.cen T w i) (HC.per T w i) = 0 := by
  have SC := Prim.smallCopy S hM hi (F.center_per (w ++ [i]))
  exact ⟨SC.sub_Xp SC.center, SC.center'⟩

/-- **The data of case (a)**: at every parameter of a primitive copy an admissible pair of class
`y` whose class of paths is that of the copy, and `f_c` satisfies the hypotheses of Proposition
6.1. -/
lemma case_a [T.Quarter] (hDC : Pseudo.DiskChart) (hCF : Pseudo.CollapseFact) (hJ :
    Prim.JordanFact) (hAF : Prim.ArcFact) (M71 : McM71) (hM : IsPreconnected M) (F : SizeFacts T)
    (S : Prim.SmallJuliaSets T 𝒦) (hT : TuningClass T 𝒦) (hR : Pseudo.Rays R) (hC : CenterFacts T
        R) (hi : ¬ T.satellite i) (hp : 2 ≤ HC.per T w i) (y : M) :
    ∃ E V, HC.Adm (HC.per T w i) (HC.pt T w i y) E V ∧ HC.Cls y (f (HC.pt T w i y))^[HC.per T w i]
        E ∧ HC.Kf (f (HC.pt T w i y))^[HC.per T w i] E = 𝒦 (w ++ [i]) y ∧
      Pseudo.PlanarPair (HC.pt T w i y) (Homeomorph.refl ℂ) (HC.per T w i) 1 0 fun j => (f (HC.pt
          T w i y))^[j] '' HC.Kf (f (HC.pt T w i y))^[HC.per T w i] E := by
  obtain ⟨E, V, h1, h2, h3⟩ := exists_adm (w := w) M71 S hT hi (by omega) y
  have A := adm_hc h1
  have hcl := linked_copy (w := w) hDC hCF hJ hAF hM F S hR hC hi y A.disk (isBounded_ball.subset
      A.sub8) (h3 ▸ HC.Kf_subset.trans A.sub') fun j h4 h5 => A.z_notMem h4 h5
  obtain ⟨D, hD⟩ := hC.basin w i hi
  exact ⟨E, V, h1, h2, h3, planarPair_id hDC hCF hp (pt_norm y) h1 h2.1 h2.2.1 hcl hD⟩

/-- **`Height.PrimitiveCopies`** from accepted facts: the disjointness is Lemma 5.1, the marking
is Lemma 7.5 with the remark of Section 2.4. -/
theorem primitiveCopies [T.Quarter] (hDC : Pseudo.DiskChart) (hCF : Pseudo.CollapseFact)
    (hJ : Prim.JordanFact) (hAF : Prim.ArcFact) (hCC : CoverConf) (M71 : McM71) (hM :
    IsPreconnected M)
    (F : SizeFacts T) (S : Prim.SmallJuliaSets T 𝒦) (hT : TuningClass T 𝒦) (hR : Pseudo.Rays R)
        (hC : CenterFacts T R) : Height.PrimitiveCopies T := by
  intro w i hi y
  have hp : 2 ≤ HC.per T w i := by
    have h1 := T.one_le_wordPeriod w
    have h2 := T.two_le_period i
    have h3 : HC.per T w i = T.wordPeriod w * T.period i := by simp [HC.per, TuningData.wordPeriod]
    rw [h3]; nlinarith
  obtain ⟨E, V, -, h2, -, H⟩ := case_a (w := w) hDC hCF hJ hAF M71 hM F S hT hR hC hi hp y
  have H' := PlanarPairs.markedPair_of_planarPair hCF H hp
  obtain ⟨h, P, χ, J, m, F1, F2⟩ := hCC _ _ _ H hp
  exact ⟨_, h, P, χ, J, m, H.cycle.zero_mem, H'.cycle, F1, F2, H'.marked⟩

/-- **The inputs `HC.New8` of Section 8** (Propositions 6.1 and 7.4, Lemmas 7.1 and 7.2) with
absolute constants. -/
theorem new8 {Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop} (h31 : Height.Theorem31) (hQ : Funnel.QCFacts Q)
    (hcov : Pseudo.CoverFact Q) (hRM : Ident.RiemannMapping)
    (hDC : Pseudo.DiskChart) (hCF : Pseudo.CollapseFact) (hJ : Prim.JordanFact) (hAF :
        Prim.ArcFact) (M71 : McM71) :
    ∃ b > 0, ∃ D > 0, ∃ θ < 1, ∀ {T : TuningData} [T.Quarter] {𝒦 : List T.P → M → Set ℂ}
        {R : ℂ → ℝ → ℝ → ℂ}, IsPreconnected M → SizeFacts T → Prim.SmallJuliaSets T 𝒦 →
      TuningClass T 𝒦 → Pseudo.Rays R → CenterFacts T R → HC.New8 T b D θ := by
  obtain ⟨κs, hκs, m₀, hm₀, b, hb, Ds, hDs, h61⟩ := PlanarPairs.prop61 hQ hcov hCF h31
  refine ⟨b, hb, Ds, hDs, th m₀, th_lt m₀, fun {T} [T.Quarter] {𝒦 R} hM F S hT hR hC => ?_⟩
  have hper : ∀ w i, 2 ≤ HC.per T w i := fun w i => by
    have h1 := T.one_le_wordPeriod w
    have h2 := T.two_le_period i
    have h3 : HC.per T w i = T.wordPeriod w * T.period i := by simp [HC.per, TuningData.wordPeriod]
    rw [h3]; nlinarith
  refine ⟨?_, ?_, Prim.lemma71, ?_⟩
  · -- Proposition 6.1 for `f_c`
    intro w i hi y
    have hp := hper w i
    obtain ⟨E, V₀, h1, h2, -, H⟩ := case_a (w := w) hDC hCF hJ hAF M71 hM F S hT hR hC hi hp y
    set p := HC.per T w i
    set c := HC.pt T w i y
    obtain ⟨V, V', hRec⟩ := h61 _ _ _ _ _ _ H hp le_rfl hκs.le hb
    simp only [Function.iterate_zero, image_id_eq, id] at hRec
    have hKV : HC.Kf (f c)^[p] E ⊆ V' := fun x hx => hRec.nbhd (by
      change infDist x _ ≤ _
      rw [infDist_zero_of_mem hx]; exact mul_nonneg hb.le diam_nonneg)
    have A := adm_pseudo hRM (by omega) (Pseudo.adm_of_recovered (by omega) hb.le hRec h2.1
        (HC.Kf_maps h2.1))
    have h0 : 0 ∈ HC.Kf (f c)^[p] V' := fun n => hKV (by
      induction n with
      | zero => exact h2.1
      | succ n ih => rw [Function.iterate_succ_apply']; exact HC.Kf_maps ih)
    have hKK : HC.Kf (f c)^[p] V' = HC.Kf (f c)^[p] E := (M71 p c E V₀ V' V (by omega)
        h1.ql A.ql h2.1 h2.2.1 h0).symm
    refine ⟨V', V, A, h2.transfer hKK h1.ql.isOpen HC.Kf_subset fun _ _ => rfl, ?_⟩
    rw [hKK]
    exact bd_of_recovered hm₀ hRec A h1.ql.isCompact_Kf (nontrivial_K (by omega) h1 h2.1)
  · -- Proposition 7.4
    intro w i hi c E V hc4 hA hL hz g S' S₀ N hg h0 hconn hg1 hN hKN hNE hconv
    have hgp := hg.pull (h0 1)
    have H := quadLike_of_ql hgp (ql_bdd hg) (by rw [Kf_pull_eq]; exact hconn)
    rw [Kf_pull_eq] at H
    have hcX := fun n => cen_Xp (w := w n) (i := i n) hM F S (hi n)
    have := Pseudo.proposition_7_4 hDC hCF hκs hb h61 (fun n => hper (w n) (i n))
        (fun n => hC.basin (w n) (i n) (hi n)) hc4 (fun n => adm_hc (hA n))
      (fun n => (linked_iff (hcX n).1 (hcX n).2).1 (hL n)) hz H hg1 hN hKN hconv hNE
    filter_upwards [this] with n hn
    obtain ⟨V₁, V₁', hRec, hAd, -, hcl⟩ := hn
    have A := adm_pseudo hRM (by have := hper (w n) (i n); omega) hAd
    refine ⟨V₁', V₁, A, bd_of_recovered hm₀ hRec A (H.isCompact_K.image (by fun_prop)) ?_,
        (linked_iff (hcX n).1 (hcX n).2).2 hcl⟩
    exact ⟨0, ⟨0, h0, mul_zero _⟩, _, ⟨g 0, HC.Kf_maps h0, rfl⟩, by
      change (0 : ℂ) ≠ _ * g 0
      rw [hg1, mul_one]; exact (hz n).symm⟩
  · -- Lemma 7.2
    intro w i hi y E V hA h0
    have hp := hper w i
    obtain ⟨E₀, V₀, h1, h2, h3⟩ := exists_adm (w := w) M71 S hT hi (by omega) y
    have hKK := M71 _ _ E₀ V₀ E V (by omega) h1.ql hA.ql h2.1 h2.2.1 h0
    have A := adm_hc hA
    have hcX := cen_Xp (w := w) (i := i) hM F S hi
    refine (linked_iff hcX.1 hcX.2).2 (linked_copy (w := w) hDC hCF hJ hAF hM F S hR hC hi y
        A.disk (isBounded_ball.subset A.sub8) ?_ fun j h4 h5 => A.z_notMem h4 h5)
    rw [← h3, hKK]; exact HC.Kf_subset.trans A.sub'

end copy

/-! ## 9. The theorem -/

/-- **Everything `MLC.mlc` needs about primitive copies**, from linear amplification. The only NEW
hypothesis is `h31` ([Jas26a, Theorem 3.1]). The level `L₀` depends on the constant of
`h31` (and on `Q`) only; it is chosen before the tuning data, the copy and the period.

ACCEPTED hypotheses. Textbook: `hQ`, `hcov`, `hCC` (quasiconformal maps, annular covers), `hRM`
(Riemann mapping theorem), `hDC`, `hCF`, `hJ`, `hAF` (plane topology). Dynamics: `M71`
[McM94, Theorem 7.1]; `hM` (`M` is connected); `SizeFacts`; `HC.Lit8` ([Lyu99], [McM94], [DH85]);
`Prim.SmallJuliaSets`, `TuningClass` (small filled Julia sets and tuning maps); `Pseudo.Rays`
(external rays); `CenterFacts` (centers of primitive copies). -/
theorem primitive {Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop} (h31 : Height.Theorem31) (hQ : Funnel.QCFacts
    Q) (hcov : Pseudo.CoverFact Q) (hCC : CoverConf) (hRM : Ident.RiemannMapping)
    (hDC : Pseudo.DiskChart) (hCF : Pseudo.CollapseFact) (hJ : Prim.JordanFact) (hAF :
        Prim.ArcFact) (M71 : McM71) :
    ∃ L₀ > 0, ∀ L ≥ L₀, ∀ {T : TuningData} [T.Quarter] {𝒦 : List T.P → M → Set ℂ}
        {R : ℂ → ℝ → ℝ → ℂ}, IsPreconnected M → SizeFacts T → HC.Lit8 T → Prim.SmallJuliaSets T 𝒦 →
      TuningClass T 𝒦 → Pseudo.Rays R → CenterFacts T R → Height.PrimitiveCopies T ∧ ChartsAt T
          (Omega T L) := by
  obtain ⟨b, hb, D, hD, θ, hθ, h⟩ := new8 h31 hQ hcov hRM hDC hCF hJ hAF M71
  refine ⟨2 * (D ^ 2 / b ^ 2) + 1, by positivity, fun L hL {T} [T.Quarter] {𝒦 R} hM F A8 S hT hR
      hC => ⟨primitiveCopies hDC hCF hJ hAF hCC M71 hM F S hT hR hC, ?_⟩⟩
  exact HC.chartsAt hb hD hθ (by linarith) A8 (h hM F S hT hR hC)

end MLC.Primitive
