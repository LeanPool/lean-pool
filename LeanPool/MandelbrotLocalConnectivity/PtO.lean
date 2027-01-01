/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlC
public import LeanPool.MandelbrotLocalConnectivity.MilSJ
public import LeanPool.MandelbrotLocalConnectivity.PtI

/-! # Bushes in the normal form: disks, filled covers

Package B6 of `notes-review/PartB-blueprint.md`.

* `hull_of_unif`: a bounded conformal disk has no holes (`Unif.Hull`); `hull_pre`: this passes to
  preimages;
* `norm_filled`: a filled cover (`Fl.Filled`) in the unit disk, with a given point at `0`; `acE`,
  `colE`, `outer_filled`: its strip chart is an annular cover, and a collar, at both ends;
  `rho_inj`.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Fl

noncomputable section
namespace MLC.Pt

private lemma b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

/-! ## 1. Sets without holes -/

lemma hull_of_compl {O : Set ℂ} (hb : Bornology.IsBounded O) (hc : IsPreconnected Oᶜ) :
    MLC.Unif.Hull O := fun K hK _ x hx hB =>
  by
  by_contra h
  have h1 : Oᶜ ⊆ connectedComponentIn Kᶜ x :=
    hc.subset_connectedComponentIn h (compl_subset_compl.2 hK)
  exact
    NormedSpace.unbounded_univ ℂ ℂ
      ((hb.union (hB.subset h1)).subset (by rw [union_compl_self]))

/-- a bounded conformal disk has no holes -/
lemma hull_of_unif {O : Set ℂ} {ψ : ℂ → ℂ} {a : ℂ} (h : Unif ψ O a)
    (hb : Bornology.IsBounded O) : MLC.Unif.Hull O := fun K hK hKc x hx hB =>
  by
  by_contra hxO
  obtain ⟨R, hR⟩ := (hb.union hB).subset_closedBall 0
  have hbn : ((|R| + 1 : ℝ) : ℂ) ∉ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)];
    have := le_abs_self R; linarith
  set b : ℂ := ((|R| + 1 : ℝ) : ℂ) with hbd
  have hbO : b ∉ O := fun h => hbn (hR (.inl h))
  have hO : ∀ z ∈ ball (0 : ℂ) 1, ψ z ∈ O := fun z hz => h.image ▸ mem_image_of_mem ψ hz
  obtain ⟨l, -, l1, l2⟩ :=
    Koebe.exists_log (q := fun z => (ψ z - x) / (ψ z - b))
      ((h.diff.sub_const x).div (h.diff.sub_const b) fun z hz =>
        sub_ne_zero.2 fun e => hbO (e ▸ hO z hz))
      fun z hz =>
      div_ne_zero (sub_ne_zero.2 fun e => hxO (e ▸ hO z hz))
        (sub_ne_zero.2 fun e => hbO (e ▸ hO z hz))
  have h0 : (ψ 0 - x) / (ψ 0 - b) ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 fun e => hxO (e ▸ hO 0 b0))
      (sub_ne_zero.2 fun e => hbO (e ▸ hO 0 b0))
  have hKi : K ⊆ ψ '' ball 0 1 := h.image ▸ hK
  have k1 :
    ContinuousOn
      (fun z => l (Function.invFunOn ψ (ball 0 1) z) + log ((ψ 0 - x) / (ψ 0 - b))) K :=
    ((show ContinuousOn l (ball 0 1) from fun z hz =>
              (l1 z hz).continuousAt.continuousWithinAt).comp
          ((inv_holo h.diff h.inj isOpen_ball).continuousOn.mono hKi) fun z hz =>
          Function.invFunOn_mem (hKi hz)).add
      continuousOn_const
  have k2 :=
    MilS.joined_of_log hKc.isClosed hx (fun h => hbO (hK h)) hB k1 fun z hz => by
      rw [exp_add, l2 _ (Function.invFunOn_mem (hKi hz)), exp_log h0, div_mul_cancel₀ _ h0,
        Function.invFunOn_eq (hKi hz)]
  exact hbn (hR (.inr k2))

/-- preimages of sets without holes under an open map of the disk -/
lemma hull_pre {g : ℂ → ℂ} (hg : ContinuousOn g (ball 0 1))
    (ho : ∀ O ⊆ ball (0 : ℂ) 1, IsOpen O → IsOpen (g '' O)) {O : Set ℂ}
    (hO : MLC.Unif.Hull O) : MLC.Unif.Hull {x | ‖x‖ < 1 ∧ g x ∈ O} :=
  fun K hK hKc x hx hB =>
  by
  set B := connectedComponentIn Kᶜ x with hBd
  have hKb : K ⊆ ball 0 1 := fun y hy => mem_ball1.2 (hK hy).1
  have hBb : B ⊆ ball 0 1 := fun y hy =>
    by
    refine
      hull_of_compl isBounded_ball (Sides.compl_ball 0 one_pos) K hKb hKc y
        (connectedComponentIn_subset _ _ hy) ?_
    rwa [← connectedComponentIn_eq hy]
  have hxB : x ∈ B := mem_connectedComponentIn hx
  refine ⟨mem_ball1.1 (hBb hxB), ?_⟩
  have hgK : IsCompact (g '' K) := hKc.image_of_continuousOn (hg.mono hKb)
  have hgKO : g '' K ⊆ O := by rintro _ ⟨y, hy, rfl⟩; exact (hK hy).2
  by_cases h : g x ∈ g '' K
  · exact hgKO h
  have hcl : IsClosed (K ∪ B) :=
    by
    have h1 : closure B ⊆ K ∪ B := fun y hy =>
      by
      by_cases hyB : y ∈ B
      · exact .inr hyB
      · left
        have :=
          Near.frontier_comp hKc.isClosed x
            (show y ∈ frontier B from ⟨hy, fun h => hyB (interior_subset h)⟩)
        exact this
    exact isClosed_of_closure_subset (by
          rw [closure_union, hKc.isClosed.closure_eq]
          exact union_subset subset_union_left h1)
  have hc : IsCompact (K ∪ B) :=
    Metric.isCompact_of_isClosed_isBounded hcl (hKc.isBounded.union hB)
  have hgc : IsCompact (g '' (K ∪ B)) :=
    hc.image_of_continuousOn (hg.mono (union_subset hKb hBb))
  refine hO _ hgKO hgK _ h (hgc.isBounded.subset ?_)
  have hp : IsPreconnected (connectedComponentIn (g '' K)ᶜ (g x)) :=
    isPreconnected_connectedComponentIn
  have h2 : connectedComponentIn (g '' K)ᶜ (g x) ⊆ g '' B :=
    by
    by_contra hn
    obtain ⟨y, hy, hy'⟩ := not_subset.1 hn
    have split :
      ∀ w ∈ connectedComponentIn (g '' K)ᶜ (g x), w ∈ g '' (K ∪ B) → w ∈ g '' B :=
      fun w hw ⟨u, hu, e⟩ => by
      rcases hu with hu | hu
      · exact absurd ⟨u, hu, e⟩ (connectedComponentIn_subset _ _ hw)
      · exact ⟨u, hu, e⟩
    obtain ⟨w, hw, hw1, hw2⟩ :=
      hp (g '' B) (g '' (K ∪ B))ᶜ (ho B hBb hKc.isClosed.isOpen_compl.connectedComponentIn)
        hgc.isClosed.isOpen_compl
        (fun w hw => by
          by_cases h : w ∈ g '' (K ∪ B)
          · exact .inl (split w hw h)
          · exact .inr h)
        ⟨g x, mem_connectedComponentIn h, mem_image_of_mem g hxB⟩
        ⟨y, hy, fun h => hy' (split y hy h)⟩
    exact hw2 (image_mono subset_union_right hw1)
  exact h2.trans (image_mono subset_union_right)

/-- an injective image of a set without holes has no holes -/
lemma hull_inj {N : Set ℂ} (hN : IsOpen N) (hc : IsConnected N) (hb : Bornology.IsBounded N)
    (hH : MLC.Unif.Hull N) {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W N) (hi : InjOn W N)
    (hWb : Bornology.IsBounded (W '' N)) : MLC.Unif.Hull (W '' N) :=
  by
  obtain ⟨a, ha⟩ := hc.nonempty
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, -⟩ :=
    Unif.riemannMapping Uz.planeUnif schoenflies N hN hc.isPreconnected
      (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)) hH a ha
  refine
    hull_of_unif (ψ := fun z => W (ψ z)) (a := W (ψ 0))
      ⟨hW.comp h1 h2, fun x hx y hy e => by rw [← h5 x hx, hi (h2 hx) (h2 hy) e, h5 y hy],
        ?_, rfl⟩
      hWb
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, h2 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨χ x, h4 hx, by simp only [h6 x hx]⟩

/-! ## 2. Filled covers in the unit disk -/

section filled
variable {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D' K' : Set ℂ} {ρ E : ℂ → ℂ}

lemma fcont (F : Filled U 𝒦 K h P D' K' ρ E) : Cont K' :=
  ⟨F.cpt, F.conn, F.full, Set.nontrivial_of_image ρ K' (F.img.symm ▸ F.k_nt)⟩

/-- a filled cover in the unit disk, with a given point of the hole at `0` -/
theorem norm_filled (F : Filled U 𝒦 K h P D' K' ρ E) {α : ℂ} (hα : α ∈ K) :
    ∃ K₁ ρ₁ E₁, Filled U 𝒦 K h P (ball 0 1) K₁ ρ₁ E₁ ∧ (0 : ℂ) ∈ K₁ ∧ ρ₁ 0 = α :=
  by
  obtain ⟨y, hy, hyα⟩ : α ∈ ρ '' K' := F.img ▸ hα
  obtain ⟨ψ, a, U1⟩ := F.disk
  obtain ⟨b, hb, hby⟩ : y ∈ ψ '' ball 0 1 := U1.image ▸ F.sub hy
  have hb1 := mem_ball1.1 hb
  set φ : ℂ → ℂ := fun z => ψ (mob b z) with hφ
  have φd : DifferentiableOn ℂ φ (ball 0 1) :=
    U1.diff.comp (differentiableOn_mob hb1) (mapsTo_mob hb1)
  have φi : InjOn φ (ball 0 1) := fun z hz w hw e =>
    by
    have := congrArg (mob (-b)) (U1.inj (mapsTo_mob hb1 hz) (mapsTo_mob hb1 hw) e)
    rwa [mob_mob_neg hb1 (mem_ball1.1 hz), mob_mob_neg hb1 (mem_ball1.1 hw)] at this
  have φm : φ '' ball 0 1 = D' := by
    rw [← U1.image]; ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, mapsTo_mob hb1 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact
        ⟨mob (-b) z, mem_ball1.2 (mob_neg_lt hb1 (mem_ball1.1 hz)), by
          simp only [hφ, mob_neg_mob hb1 (mem_ball1.1 hz)]⟩
  have φ0 : φ 0 = y := by simp only [hφ, mob_zero, hby]
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_inv isOpen_ball φd φi
  rw [φm] at s1 s2 s3 s4
  have σi : InjOn σ D' := fun z hz w hw e => by rw [← s4 z hz, e, s4 w hw]
  have σm : σ '' D' = ball 0 1 :=
    Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact s3 hz) fun z hz =>
      ⟨φ z, φm ▸ mem_image_of_mem φ hz, s5 z hz⟩
  have hφD : ∀ z ∈ ball (0 : ℂ) 1, φ z ∈ D' := fun z hz => φm ▸ mem_image_of_mem φ hz
  have C1 : Cont (σ '' K') := cont_image F.d_open s2 σi (fcont F) F.sub σm
  have mK : ∀ z ∈ ball (0 : ℂ) 1, z ∈ σ '' K' ↔ φ z ∈ K' := fun z hz =>
    by
    constructor
    · rintro ⟨w, hw, rfl⟩; rwa [s4 w (F.sub hw)]
    · exact fun h => ⟨_, h, s5 z hz⟩
  have hE : ∀ z ∈ S h, E z ∈ D' := fun z hz => (F.e_maps hz).1
  refine
    ⟨σ '' K', fun z => ρ (φ z), fun z => σ (E z), ?_, ⟨y, hy, by rw [← φ0, s5 0 b0]⟩, by
      simp only [φ0, hyα]⟩
  exact
    { k_cpt := F.k_cpt, k_conn := F.k_conn, k_full := F.k_full, k_nt := F.k_nt,
      k_sub := F.k_sub, ac := F.ac
      disk := ⟨id, 0, differentiableOn_id, injOn_id _, image_id _, rfl⟩
      bdd := isBounded_ball
      sub := by rintro _ ⟨w, hw, rfl⟩; exact s3 (F.sub hw)
      cpt := C1.cpt, conn := C1.conn, full := C1.full
      holo := F.holo.comp φd hφD
      imm := fun z hz =>
        by
        have h1 := (F.holo.differentiableAt (F.d_open.mem_nhds (hφD z hz))).hasDerivAt
        have h2 := (φd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
        have h3 : deriv (fun z => ρ (φ z)) z = _ := (h1.comp z h2).deriv
        rw [h3];
        exact
          mul_ne_zero (F.imm _ (hφD z hz))
            (Koebe.deriv_ne_zero_of_injOn isOpen_ball φd φi hz)
      maps := fun z hz => F.maps (hφD z hz)
      near := by
        obtain ⟨O, o1, o2, o3, o4⟩ := F.near
        refine
          ⟨ball 0 1 ∩ φ ⁻¹' O, φd.continuousOn.isOpen_inter_preimage isOpen_ball o1, ?_,
            inter_subset_left, fun z hz w hw e => φi hz.1 hw.1 (o4 hz.2 hw.2 e)⟩
        rintro _ ⟨w, hw, rfl⟩;
        exact ⟨s3 (F.sub hw), by rw [mem_preimage, s4 w (F.sub hw)]; exact o2 hw⟩
      img := by
        rw [← F.img]; ext w; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp only [s4 x (F.sub hx)]⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, by simp only [s4 x (F.sub hx)]⟩
      pre := by
        ext z; constructor
        · rintro ⟨h1, h2⟩
          exact (mK z h1).2 (F.pre ▸ ⟨hφD z h1, h2⟩)
        · intro hz
          have h1 : z ∈ ball (0 : ℂ) 1 := by obtain ⟨w, hw, rfl⟩ := hz; exact s3 (F.sub hw)
          have h2 := (mK z h1).1 hz
          rw [← F.pre] at h2
          exact ⟨h1, h2.2⟩
      e_holo := s2.comp F.e_holo hE
      e_per := fun z hz => by simp only [F.e_per z hz]
      e_img := by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩
          exact
            ⟨s3 (hE z hz), fun h =>
              (F.e_maps hz).2
                (by have := (mK _ (s3 (hE z hz))).1 h; rwa [s4 _ (hE z hz)] at this)⟩
        · rintro ⟨h1, h2⟩
          obtain ⟨z, hz, e⟩ := F.e_onto' (hφD w h1) fun h => h2 ((mK w h1).2 h)
          exact ⟨z, hz, by simp only [e, s5 w h1]⟩
      e_inj := fun z hz w hw e => F.e_inj z hz w hw (σi (hE z hz) (hE w hw) e)
      e_lift := fun z hz => by simp only [s4 _ (hE z hz)]; exact F.e_lift z hz
      e_low := fun O hO hKO =>
        by
        obtain ⟨ε, e1, e2⟩ :=
          F.e_low (D' ∩ σ ⁻¹' O) (s2.continuousOn.isOpen_inter_preimage F.d_open hO)
            fun w hw => ⟨F.sub hw, hKO (mem_image_of_mem σ hw)⟩
        exact ⟨ε, e1, fun z hz h => (e2 z hz h).2⟩ }

/-- the strip chart is an annular cover of `D' ∖ K'` -/
theorem acE (F : Filled U 𝒦 K h P D' K' ρ E) : AC K' (D' \ K') E h
    where
  h_pos := F.ac.h_pos
  diff := F.e_holo
  maps := fun _ hz => F.e_maps hz
  deriv_ne := fun _ hz => F.e_deriv hz
  period := F.e_per
  surj := fun _ hy => F.e_onto' hy.1 hy.2
  lift := fun C hC g hg hm y₀ hy₀ a ha hE =>
    by
    have hρ : ∀ y ∈ C, ρ (g y) ∉ 𝒦 := fun y hy h => (hm hy).2 (F.pre ▸ ⟨(hm hy).1, h⟩)
    obtain ⟨G, g1, g2, g3, g4⟩ :=
      F.ac.lift C hC (fun y => ρ (g y)) (F.holo.continuousOn.comp hg fun y hy => (hm hy).1)
        (fun y hy => ⟨F.maps (hm hy).1, hρ y hy⟩) y₀ hy₀ a ha (by rw [← F.e_lift a ha, hE])
    refine ⟨G, g1, g2, ?_, g4⟩
    exact
      lift_uniq F.d_open hC.isPreconnected F.holo F.imm (F.e_holo.continuousOn.comp g1 g2)
        hg (fun y hy => (F.e_maps (g2 hy)).1)
        (fun y hy => by rw [F.e_lift _ (g2 hy), g3 y hy]) hy₀ (by rw [g4, hE])
  low := F.e_low
  inj := ⟨1, one_pos, fun z hz w hw _ _ e => F.e_inj z hz w hw e⟩
  onto := fun _ ht => F.e_near ht

/-- the whole strip chart is a collar -/
theorem colE (F : Filled U 𝒦 K h P D' K' ρ E) : Collar K' E h :=
  by
  have A := acE F
  refine
    ⟨F.cpt, F.conn, F.e_holo.continuousOn, fun O hO ho => isOpen_iff_mem_nhds.2 ?_, F.e_per,
      F.e_inj, fun z hz => (F.e_maps hz).2, fun t ht htH =>
      isOpen_iff_mem_nhds.2 fun x hx => ?_, F.e_low⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [← (A.strict (hO hz)).map_nhds_eq (A.deriv_ne z (hO hz))];
    exact image_mem_map (ho.mem_nhds hz)
  · rcases hx with hx | ⟨z, hz, rfl⟩
    · obtain ⟨O, o1, o2, o3⟩ := F.e_near ht
      filter_upwards [o1.mem_nhds (o2 hx)] with u hu
      by_cases h : u ∈ K'
      · exact .inl h
      · obtain ⟨z, h1, h2, h3⟩ := o3 u hu h
        exact .inr ⟨z, ⟨h1.1, h2⟩, h3⟩
    · have hz' : z ∈ S h := S_mono htH.le hz
      rw [← (A.strict hz').map_nhds_eq (A.deriv_ne z hz')]
      exact mem_of_superset (image_mem_map ((isOpen_S t).mem_nhds hz)) subset_union_right

/-- `ρ` is injective on the hole with its embedded half collar -/
lemma rho_inj (F : Filled U 𝒦 K h P D' K' ρ E) : InjOn ρ (D K' E (h / 2)) :=
  by
  have hs : S (h / 2) ⊆ S h := S_mono (by linarith [F.ac.h_pos])
  have hd : Disjoint K (U \ 𝒦) := disjoint_left.2 fun x h1 h2 => h2.2 (F.k_sub h1)
  have C := F.ac.collar F.k_cpt F.k_conn hd
  obtain ⟨O, -, o2, -, o4⟩ := F.near
  have hk : ∀ x ∈ K', ρ x ∈ 𝒦 := fun x hx => (F.pre.symm ▸ hx : x ∈ D' ∩ ρ ⁻¹' 𝒦).2
  have hs' : ∀ z ∈ S (h / 2), ρ (E z) ∉ 𝒦 := fun z hz => by
    rw [F.e_lift z (hs hz)]
    exact (F.ac.maps (hs hz)).2
  rintro x (hx | ⟨z, hz, rfl⟩) y (hy | ⟨w, hw, rfl⟩) e
  · exact o4 (o2 hx) (o2 hy) e
  · exact absurd (e ▸ hk x hx) (hs' w hw)
  · exact absurd (e ▸ hk y hy) (hs' z hz)
  · rw [F.e_lift z (hs hz), F.e_lift w (hs hw)] at e
    obtain ⟨n, rfl⟩ := C.inj z hz w hw e
    rw [F.e_int (hs hz)]

/-- the other end of the strip chart is the annular cover at the circle -/
theorem outer_filled (F : Filled U 𝒦 K h P (ball 0 1) K' ρ E) :
    OuterCover (ball 0 1) K' h fun z => E (h * I - z) :=
  by
  have A := acE F
  have hh := F.ac.h_pos
  have hm : ∀ {t : ℝ} {z : ℂ}, (h * I - z).im = h - z.im := fun {t z} => by simp
  have hS : ∀ {z : ℂ}, z ∈ S h → h * I - z ∈ S h := fun {z} hz =>
    by
    have e : (h * I - z).im = h - z.im := by simp
    exact ⟨by rw [e]; linarith [hz.2], by rw [e]; linarith [hz.1]⟩
  have inj : ∀ z ∈ S h, ∀ w ∈ S h, E (h * I - z) = E (h * I - w) → ∃ n : ℤ, w = z + n :=
    fun z hz w hw e => by
    obtain ⟨n, hn⟩ := F.e_inj _ (hS hz) _ (hS hw) e
    exact ⟨-n, by push_cast; linear_combination -hn⟩
  have hs : S (h / 2) ⊆ S h := S_mono (by linarith)
  refine
    ⟨hh, F.e_holo.comp (by fun_prop) fun z hz => hS hz, fun z hz => ?_,
      ⟨fun z hz => F.e_maps (hS hz), ?_⟩, fun z hz w hw => inj z (hs hz) w (hs hw),
      fun C hC hCc => ?_⟩
  · have := F.e_int (hS (Fl.add_one_mem hz)) 1
    rw [← this]; congr 1; push_cast; ring
  · let σ : S h ≃ₜ S h :=
      { toFun := fun z => ⟨h * I - z, hS z.property⟩
        invFun := fun z => ⟨h * I - z, hS z.property⟩
        left_inv := fun z => Subtype.ext (by simp)
        right_inv := fun z => Subtype.ext (by simp)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (A.covering (isOpen_ball.sdiff F.cpt.isClosed)).comp_homeomorph σ
  · -- a compact set is below a line of the strip
    have CE := colE F
    obtain ⟨t, t0, t1, ht⟩ : ∃ t, 0 < t ∧ t < h ∧ C ⊆ D K' E t :=
      by
      have hmono : Monotone fun n : ℕ => D K' E (h * (1 - 1 / (n + 2))) := fun n m hnm =>
        D_mono (by gcongr)
      have hin :
        ∀ n : ℕ, 0 < h * (1 - 1 / ((n : ℝ) + 2)) ∧ h * (1 - 1 / ((n : ℝ) + 2)) < h :=
        fun n =>
        by
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith only [Nat.cast_nonneg (α := ℝ) n]
        have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        exact ⟨mul_pos hh (by linarith), by nlinarith⟩
      obtain ⟨n, hn⟩ :=
        hCc.elim_directed_cover (fun n : ℕ => D K' E (h * (1 - 1 / (n + 2))))
          (fun n => CE.nhd _ (hin n).1 (hin n).2)
          (fun x hx => by
            by_cases hxK : x ∈ K'
            · exact mem_iUnion.2 ⟨0, .inl hxK⟩
            · obtain ⟨z, hz, rfl⟩ := F.e_onto' (hC hx) hxK
              obtain ⟨n, hn⟩ := exists_nat_gt (h / (h - z.im))
              have h1 : 0 < h - z.im := by linarith [hz.2]
              refine mem_iUnion.2 ⟨n, .inr ⟨z, ⟨hz.1, ?_⟩, rfl⟩⟩
              rw [div_lt_iff₀ h1] at hn
              have h2 : h / ((n : ℝ) + 2) < h - z.im := by
                rw [div_lt_iff₀ (by positivity)]
                nlinarith
              change z.im < h * (1 - 1 / ((n : ℝ) + 2))
              rw [mul_sub, mul_one, mul_one_div]
              linarith) hmono.directed_le
      exact ⟨_, (hin n).1, (hin n).2, hn⟩
    refine ⟨h - t, by linarith, fun z hz hz' hzC => ?_⟩
    have e : (h * I - z).im = h - z.im := by simp
    rcases ht hzC with h1 | ⟨w, hw, h1⟩
    · exact (F.e_maps (hS hz)).2 h1
    · obtain ⟨n, hn⟩ := F.e_inj w (S_mono t1.le hw) _ (hS hz) h1
      have := congrArg im hn
      rw [e] at this; simp at this; linarith [hw.2]
end filled

end MLC.Pt
