/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitRenA
public import LeanPool.MandelbrotLocalConnectivity.FirstStep
public import TauCeti.Topology.Continuum
public import TauCeti.Analysis.Normed.Module.FilledHull
public import TauCeti.Analysis.Complex.Conformal.SimplyConnected

/-! # Quadratic-like maps with any critical point

Components of preimages, full and connected filled Julia sets, and inverse branches.

`LitRen.QE g U V e` is a quadratic-like map `g : U → V` with critical point `e`, in Riemann maps.
* `QE.proper`, `QE.lift`, `QE.lift_iter`: `g` is proper; maps of the disk into `V \ {g e}` lift;
  maps of the disk into `V \ K` lift through `g^k`.
* `QE.pull_comp`: a component of the preimage of a connected open set `S ⊆ V` is mapped ONTO `S`.
* `QE.conn`: the filled Julia set is connected if it contains the critical point.
* `hull_inv`, `QE.full`: filled Julia sets are full.
* `QE.int_of_bdd`: a point near which the iterates are bounded is not in the frontier of `K`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.McL
open MLC.HC MLC.Lit MLC.LitRen

variable {g : ℂ → ℂ} {U V : Set ℂ} {e : ℂ}

/-! ## The filled hull -/

/--
the filled hull of a compact forward invariant set is forward invariant (maximum principle)
-/
lemma hull_inv (hg : Continuous g) (ho : IsOpenMap g) {B : Set ℂ} (hB : IsCompact B)
    (hm : MapsTo g B B) : MapsTo g (TauCeti.filledHull B) (TauCeti.filledHull B) :=
  by
  intro a ha
  by_cases haB : a ∈ B
  · exact TauCeti.subset_filledHull (hm haB)
  set S := TauCeti.filledHull B \ B with hS
  have hSo : IsOpen S := hB.isClosed.isOpen_filledHull_sdiff
  have hSb : Bornology.IsBounded S :=
    (TauCeti.isBounded_filledHull.2 hB.isBounded).subset sdiff_subset
  have hc : IsCompact (closure S) := hSb.isCompact_closure
  refine
    TauCeti.subset_filledHull_of_frontier_subset
      ((hc.image hg).isBounded.subset (image_mono subset_closure)) ?_
      (mem_image_of_mem g (show a ∈ S from ⟨ha, haB⟩))
  intro y hy
  rw [(ho S hSo).frontier_eq] at hy
  obtain ⟨x, hx, rfl⟩ :=
    (closure_minimal (image_mono subset_closure) (hc.image hg).isClosed) hy.1
  have h1 : x ∉ S := fun h => hy.2 (mem_image_of_mem g h)
  exact
    hm
      (hB.isClosed.frontier_filledHull_sdiff_subset
        (by rw [hSo.frontier_eq]; exact ⟨hx, h1⟩))

/-- components are relatively closed -/
lemma comp_rel_closed {F : Set ℂ} {x y : ℂ} (hy : y ∈ closure (connectedComponentIn F x))
    (hyF : y ∈ F) : y ∈ connectedComponentIn F x :=
  by
  have hne : (connectedComponentIn F x).Nonempty := closure_nonempty_iff.1 ⟨y, hy⟩
  have hx : x ∈ F := connectedComponentIn_nonempty_iff.1 hne
  have h1 : IsPreconnected (insert y (connectedComponentIn F x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hy subset_closure)
  exact
    h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
      (insert_subset hyF (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-! ## Quadratic-like maps -/

section
variable (h : QE g U V e)
include h

lemma QE.opU : IsOpen U := by obtain ⟨⟨ψ, φ, h1, -, -⟩, -⟩ := h; exact isOpen_unif h1
lemma QE.opV : IsOpen V := by obtain ⟨⟨ψ, φ, -, h1, -⟩, -⟩ := h; exact isOpen_unif h1
lemma QE.scU : IsSimplyConnected U := by obtain ⟨⟨ψ, φ, h1, -, -⟩, -⟩ := h; exact simply_unif h1
lemma QE.scV : IsSimplyConnected V := by obtain ⟨⟨ψ, φ, -, h1, -⟩, -⟩ := h; exact simply_unif h1
lemma QE.memU : e ∈ U := by obtain ⟨⟨ψ, φ, h1, -, -⟩, -⟩ := h; exact mem_unif h1
lemma QE.sub : U ⊆ V := subset_closure.trans h.2.2

lemma QE.mapsTo : MapsTo g U V := by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  intro z hz
  rw [← h1.image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  rw [h3 t ht, ← h2.image]
  exact mem_image_of_mem _ (sq_mem_ball ht)

lemma QE.crit {z : ℂ} (hz : z ∈ U) (he : g z = g e) : z = e := by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  rw [← h1.image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [h3 t ht, ← h2.zero] at he
  have h4 : t = 0 := by simpa using h2.inj (sq_mem_ball ht) h0 he
  rw [h4, h1.zero]

/-- a quadratic-like map is proper -/
lemma QE.proper {C : Set ℂ} (hCV : C ⊆ V) (hC : IsCompact C) : IsCompact (U ∩ g ⁻¹' C) :=
  by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h2.exists_inv
  have hS : IsCompact (χ '' C) := hC.image_of_continuousOn (hχ.continuousOn.mono hCV)
  have hSb : ∀ t : ℂ, t ^ 2 ∈ χ '' C → t ∈ ball (0 : ℂ) 1 :=
    by
    rintro t ⟨w, hw, e⟩
    have h4 := mem_ball_zero_iff.1 (hm (hCV hw))
    rw [e, norm_pow] at h4
    rw [mem_ball_zero_iff]
    by_contra h5
    exact absurd h4 (not_lt.2 (one_le_pow₀ (not_lt.1 h5)))
  have hT : IsCompact {t : ℂ | t ^ 2 ∈ χ '' C} :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hS.isClosed.preimage (continuous_pow 2)) fun t ht =>
      ball_subset_closedBall (hSb t ht)
  have e : U ∩ g ⁻¹' C = ψ '' {t : ℂ | t ^ 2 ∈ χ '' C} :=
    by
    ext z; constructor
    · rintro ⟨hz, hg⟩
      rw [← h1.image] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      refine ⟨t, ⟨g (ψ t), hg, ?_⟩, rfl⟩
      rw [h3 t ht, hl _ (sq_mem_ball ht)]
    · rintro ⟨t, ht, rfl⟩
      have hb := hSb t ht
      obtain ⟨w, hw, e⟩ := ht
      refine ⟨by rw [← h1.image]; exact mem_image_of_mem _ hb, ?_⟩
      rw [mem_preimage, h3 t hb, ← e, hr w (hCV hw)]; exact hw
  rw [e]
  exact hT.image_of_continuousOn (h1.diff.continuousOn.mono fun t ht => hSb t ht)

/-- `U` is closed in the preimage of `V` -/
lemma QE.closed (hg : Continuous g) {z : ℂ} (hz : z ∈ closure U) (hz' : g z ∈ V) : z ∈ U := by
  obtain ⟨ε, hε, h2⟩ := nhds_basis_closedBall.mem_iff.1 ((QE.opV h).mem_nhds hz')
  have h3 := QE.proper h h2 (isCompact_closedBall _ _)
  have h4 : z ∈ closure (U ∩ g ⁻¹' closedBall (g z) ε) := by
    rw [mem_closure_iff_nhds] at hz ⊢
    intro N hN
    obtain ⟨x, hx, hxU⟩ := hz _ (inter_mem hN (hg.continuousAt (closedBall_mem_nhds _ hε)))
    exact ⟨x, hx.1, hxU, hx.2⟩
  rw [h3.isClosed.closure_eq] at h4; exact h4.1

/-- **Maps of the disk into `V \ {g e}` lift.** -/
lemma QE.lift {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1))
    (hm : MapsTo k (ball 0 1) V) (hne : ∀ t ∈ ball (0 : ℂ) 1, k t ≠ g e) {y : ℂ}
    (hy : y ∈ U) (hy0 : g y = k 0) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball 0 1) ∧
        MapsTo H (ball 0 1) U ∧ (∀ t ∈ ball (0 : ℂ) 1, g (H t) = k t) ∧ H 0 = y :=
  by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  obtain ⟨χ, hχ, hχm, hl, hr⟩ := h2.exists_inv
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set q : ℂ → ℂ := fun t => χ (k t) with hq
  have hqd : DifferentiableOn ℂ q (ball 0 1) := hχ.comp hk hm
  have hq0 : ∀ t ∈ ball (0 : ℂ) 1, q t ≠ 0 := fun t ht h4 =>
    hne t ht (by rw [← hr _ (hm ht), ← h2.zero]; exact congrArg φ h4)
  obtain ⟨l, l0, hld, hle⟩ := Koebe.exists_log hqd hq0
  rw [← h1.image] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  have hsq : s ^ 2 = q 0 := by rw [hq]; simp only; rw [← hy0, h3 s hs, hl _ (sq_mem_ball hs)]
  set σ : ℂ → ℂ := fun t => s * exp (l t / 2) with hσ
  have hσ2 : ∀ t ∈ ball (0 : ℂ) 1, σ t ^ 2 = q t := fun t ht =>
    by
    rw [hσ]; simp only
    rw [mul_pow, ← Complex.exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (l t / 2) = l t by push_cast; ring, hle t ht, hsq,
      mul_div_cancel₀ _ (hq0 0 b0)]
  have hσm : MapsTo σ (ball 0 1) (ball 0 1) := fun t ht =>
    by
    have h4 := mem_ball_zero_iff.1 (hχm (hm ht))
    rw [show χ (k t) = σ t ^ 2 from (hσ2 t ht).symm, norm_pow] at h4
    rw [mem_ball_zero_iff]
    by_contra h5
    exact absurd h4 (not_lt.2 (one_le_pow₀ (not_lt.1 h5)))
  have hσd : DifferentiableOn ℂ σ (ball 0 1) := fun t ht =>
    (((hld t ht).differentiableAt.div_const 2).cexp.const_mul s).differentiableWithinAt
  refine
    ⟨fun t => ψ (σ t), h1.diff.comp hσd hσm, fun t ht =>
      h1.image ▸ mem_image_of_mem _ (hσm ht), fun t ht => ?_, ?_⟩
  · rw [h3 _ (hσm ht), hσ2 t ht]; exact hr _ (hm ht)
  · simp only [hσ, l0]; simp

/-- **A component of a preimage is mapped onto.** -/
lemma QE.pull_comp (hg : Continuous g) (ho : IsOpenMap g) {S : Set ℂ} (hS : IsOpen S)
    (hSc : IsPreconnected S) (hSV : S ⊆ V) {x : ℂ} (hx : x ∈ U ∩ g ⁻¹' S) :
    S ⊆ g '' connectedComponentIn (U ∩ g ⁻¹' S) x :=
  by
  set F := U ∩ g ⁻¹' S with hF
  have hFo : IsOpen F := (QE.opU h).inter (hS.preimage hg)
  have hCo : IsOpen (connectedComponentIn F x) := hFo.connectedComponentIn
  refine
    hSc.subset_of_closure_inter_subset (ho _ hCo)
      ⟨g x, hx.2, mem_image_of_mem g (mem_connectedComponentIn hx)⟩ ?_
  rintro t ⟨ht, htS⟩
  obtain ⟨ε, hε, h2⟩ := nhds_basis_closedBall.mem_iff.1 (hS.mem_nhds htS)
  have h3 := QE.proper h (h2.trans hSV) (isCompact_closedBall _ _)
  set D := U ∩ g ⁻¹' closedBall t ε
  have hDF : D ⊆ F := fun z hz => ⟨hz.1, h2 hz.2⟩
  have h4 : IsCompact (closure (connectedComponentIn F x) ∩ D) :=
    h3.inter_left isClosed_closure
  have h5 := (h4.image hg).isClosed
  have h6 : t ∈ closure (g '' (closure (connectedComponentIn F x) ∩ D)) :=
    by
    rw [mem_closure_iff_nhds] at ht ⊢
    intro N hN
    obtain ⟨_, hx, z, hz, rfl⟩ := ht _ (inter_mem hN (closedBall_mem_nhds t hε))
    exact
      ⟨g z, hx.1, z, ⟨subset_closure hz, (connectedComponentIn_subset _ _ hz).1, hx.2⟩, rfl⟩
  rw [h5.closure_eq] at h6
  obtain ⟨z, hz, rfl⟩ := h6
  exact ⟨z, comp_rel_closed hz.1 (hDF hz.2), rfl⟩

lemma QE.compact (hg : Continuous g) : IsCompact (Kf g U) :=
  by
  have h1 : Kf g U = ⋂ n : ℕ, closure U ∩ g^[n] ⁻¹' closure U :=
    by
    ext z
    refine
      ⟨fun hz => mem_iInter.2 fun n => ⟨subset_closure (hz 0), subset_closure (hz n)⟩,
        fun hz n => ?_⟩
    refine QE.closed h hg (mem_iInter.1 hz n).2 (h.2.2 ?_)
    have := (mem_iInter.1 hz (n + 1)).2
    rwa [mem_preimage, Function.iterate_succ_apply'] at this
  rw [h1]
  exact
    h.2.1.of_isClosed_subset
      (isClosed_iInter fun n =>
        isClosed_closure.inter (isClosed_closure.preimage (hg.iterate n)))
      ((iInter_subset _ 0).trans inter_subset_left)

/-- **The filled Julia set is connected if it contains the critical point.** -/
theorem QE.conn (hg : Continuous g) (ho : IsOpenMap g) (he : e ∈ Kf g U) :
    IsPreconnected (Kf g U) :=
  by
  let P : ℕ → Set ℂ := fun n => Nat.rec V (fun _ S => U ∩ g ⁻¹' S) n
  have P0 : P 0 = V := rfl
  have PS : ∀ n, P (n + 1) = U ∩ g ⁻¹' P n := fun n => rfl
  have hsub : ∀ n, P n ⊆ V := fun n => by
    cases n with
    | zero => exact subset_rfl
    | succ n => exact inter_subset_left.trans (QE.sub h)
  have hPo : ∀ n, IsOpen (P n) := fun n => by
    induction n with
    | zero => exact QE.opV h
    | succ n ih => exact (QE.opU h).inter (ih.preimage hg)
  have hKP : ∀ n, Kf g U ⊆ P n := fun n => by
    induction n with
    | zero => exact fun z hz => QE.sub h (hz 0)
    | succ n ih => exact fun z hz => ⟨hz 0, ih (Kf_maps hz)⟩
  have hPc : ∀ n, IsPreconnected (P n) := fun n => by
    induction n with
    | zero => exact (QE.scV h).isPathConnected.isConnected.isPreconnected
    | succ n
      ih =>
      have h1 : ∀ x ∈ P (n + 1), e ∈ connectedComponentIn (P (n + 1)) x := fun x hx =>
        by
        obtain ⟨z, hz, hze⟩ :=
          QE.pull_comp h hg ho (hPo n) ih (hsub n) hx (hKP n (Kf_maps he))
        have h2 := QE.crit h (connectedComponentIn_subset _ _ hz).1 hze
        rw [h2] at hz; exact hz
      refine
        isPreconnected_of_forall e fun x hx =>
          ⟨_, connectedComponentIn_subset _ _, h1 x hx, mem_connectedComponentIn hx,
            isPreconnected_connectedComponentIn⟩
  have hcl : ∀ n, closure (P (n + 1)) ⊆ P n := fun n => by
    induction n with
    | zero => exact (closure_mono inter_subset_left).trans h.2.2
    | succ n ih =>
      intro z hz
      have h1 : g z ∈ closure (P (n + 1)) := map_mem_closure hg hz fun x hx => hx.2
      exact ⟨QE.closed h hg (closure_mono inter_subset_left hz) (hsub n (ih h1)), ih h1⟩
  have hanti : Antitone P := antitone_nat_of_succ_le fun n => subset_closure.trans (hcl n)
  have hK : Kf g U = ⋂ n, closure (P (n + 1)) :=
    by
    refine
      Subset.antisymm (subset_iInter fun n => (hKP (n + 1)).trans subset_closure)
        fun z hz n => ?_
    have h1 : ∀ n, z ∈ P n := fun n => hcl n (mem_iInter.1 hz n)
    have h2 : ∀ n z, z ∈ P (n + 1) → g^[n] z ∈ U := fun n => by
      induction n with
      | zero => exact fun z hz => hz.1
      | succ n ih => exact fun z hz => by rw [Function.iterate_succ_apply]; exact ih _ hz.2
    exact h2 n z (h1 (n + 1))
  rw [hK]
  refine
    TauCeti.isPreconnected_iInter_of_directed
      (Antitone.directed_ge fun a b hab => closure_mono (hanti (Nat.succ_le_succ hab)))
      (fun n => ?_) fun n => (hPc (n + 1)).closure
  exact h.2.1.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)

/-- **Filled Julia sets are full.** -/
theorem QE.full (hg : Continuous g) (ho : IsOpenMap g) :
    TauCeti.filledHull (Kf g U) ⊆ Kf g U :=
  by
  have h1 := hull_inv hg ho (QE.compact h hg) fun z hz => Kf_maps hz
  have h2 : TauCeti.filledHull (Kf g U) ⊆ U :=
    (TauCeti.filledHull_mono Kf_subset).trans ((QE.scU h).filledHull_subset (QE.opU h))
  intro z hz n
  refine h2 ?_
  induction n generalizing z with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (h1 hz)

/-- **Where the iterates are bounded there is no frontier of `K`.** -/
theorem QE.int_of_bdd (hg : Differentiable ℂ g) {N B : Set ℂ} (hB : Bornology.IsBounded B)
    {y : ℂ} (hN : N ∈ 𝓝 y) (hm : ∀ k : ℕ, ∀ x ∈ N, g^[k] x ∈ B) (hy : y ∈ Kf g U) :
    y ∈ interior (Kf g U) :=
  by
  obtain ⟨R, hR⟩ := hB.subset_ball 0
  have hyB : y ∈ B := by simpa using hm 0 y (mem_of_mem_nhds hN)
  have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg y) (mem_ball_zero_iff.1 (hR hyB))
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨δ, hδ, h2⟩ :=
    (QE.compact h hg.continuous).exists_thickening_subset_open (QE.opU h) Kf_subset
  set η := min ε (δ * ε / (2 * R)) with hη
  have hη0 : 0 < η := lt_min hε (by positivity)
  refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨η, hη0, fun x hx k => h2 ?_⟩)
  have h3 : MapsTo g^[k] (ball y ε) (closedBall (g^[k] y) (2 * R)) := fun w hw =>
    by
    have a1 := mem_ball_zero_iff.1 (hR (hm k w (h1 hw)));
    have a2 := mem_ball_zero_iff.1 (hR (hm k y (h1 (mem_ball_self hε))))
    rw [mem_closedBall, dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith)
  have h4 :=
    Complex.dist_le_div_mul_dist_of_mapsTo_ball (hg.iterate k).differentiableOn h3 (z := x)
      (ball_subset_ball (min_le_left _ _) hx)
  refine
    mem_thickening_iff.2
      ⟨g^[k] y, fun n => by rw [← Function.iterate_add_apply]; exact hy _,
        lt_of_le_of_lt h4 ?_⟩
  have h5 : dist x y < δ * ε / (2 * R) := lt_of_lt_of_le hx (min_le_right _ _)
  calc
    2 * R / ε * dist x y < 2 * R / ε * (δ * ε / (2 * R)) := by gcongr
    _ = δ := by field_simp

/-- **Maps of the disk into `V \ K` lift through all iterates.** -/
lemma QE.lift_iter (he : e ∈ Kf g U) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1))
    (hm : MapsTo k (ball 0 1) V) (hK : ∀ t ∈ ball (0 : ℂ) 1, k t ∉ Kf g U) (n : ℕ) :
    ∀ y,
      (∀ j < n, g^[j] y ∈ U) →
        g^[n] y = k 0 →
          ∃ H : ℂ → ℂ,
            DifferentiableOn ℂ H (ball 0 1) ∧
              MapsTo H (ball 0 1) V ∧
                (∀ t ∈ ball (0 : ℂ) 1,
                    H t ∉ Kf g U ∧ (∀ j < n, g^[j] (H t) ∈ U) ∧ g^[n] (H t) = k t) ∧
                  H 0 = y :=
  by
  induction n with
  | zero =>
    exact fun y _ hy =>
      ⟨k, hk, hm, fun t ht => ⟨hK t ht, fun j hj => absurd hj (Nat.not_lt_zero j), rfl⟩,
        hy.symm⟩
  | succ n ih =>
    intro y hy hy0
    obtain ⟨H, h1, h2, h3, h4⟩ :=
      ih (g y) (fun j hj => by rw [← Function.iterate_succ_apply]; exact hy _ (by omega))
        (by rw [← Function.iterate_succ_apply]; exact hy0)
    obtain ⟨L, l1, l2, l3, l4⟩ :=
      QE.lift h h1 h2 (fun t ht h5 => (h3 t ht).1 (h5 ▸ Kf_maps he)) (hy 0 (by omega))
        h4.symm
    refine
      ⟨L, l1, fun t ht => QE.sub h (l2 ht), fun t ht =>
        ⟨fun h5 => (h3 t ht).1 (l3 t ht ▸ Kf_maps h5), fun j hj => ?_, by
          rw [Function.iterate_succ_apply, l3 t ht]; exact (h3 t ht).2.2⟩,
        l4⟩
    rcases j with _ | j
    · exact l2 ht
    · rw [Function.iterate_succ_apply, l3 t ht]; exact (h3 t ht).2.1 j (by omega)

end

end MLC.McL
