/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignCutB

/-!
# The model side of `cut` and `whole`

* `holes_pc`: the components of `P^{-t}(D)` are path-connected, as `P^t` is a local homeomorphism
  at their boundaries and the `D_i` are closed Jordan domains.
* `mfam`: the components of `P^{-t}(⋃ V_i)`, as a family for `AlignCut.Two`.
* `endS`, `endS'`: the marking `h_{n,t}` takes the ends at `P^{-s}(D)` to the ends at `F^{-s}(𝒦)`,
  and back.
-/

@[expose] public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.AlignCut
open AlignM

section Model
variable {a : ℂ} {p : ℕ} [NeZero p]

/-- near each point the set `P^{-t}(D)` is path-connected -/
lemma loc_pc (hS : Annul.Schoenflies) (hBJ : BasinJordan) (Mo : Height.Model a p) (t : ℕ)
    {z : ℂ} (hz : z ∈ DT a p t) : ∃ N ∈ 𝓝 z, ∀ w ∈ N ∩ DT a p t, JoinedIn (DT a p t) z w :=
  by
  classical
  obtain ⟨g, Δ⟩ := exists_disks hS hBJ Mo
  have hc : Continuous (f a)^[t] := (Prim.f_cont a).iterate t
  by_cases hi : (f a)^[t] z ∈ interior (⋃ i, DD a p i)
  · obtain ⟨r, r1, r2⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) z hi
    refine ⟨_, ball_mem_nhds z r1, fun w hw => ?_⟩
    have h1 :=
      ((convex_ball z r).isPathConnected ⟨z, mem_ball_self r1⟩).joinedIn z
        (mem_ball_self r1) w hw.1
    exact h1.mono fun y hy => interior_subset (s := ⋃ i, DD a p i) (r2 hy)
  · have h1 : IsCoveringMapOn (f a)^[t] (interior (⋃ i, DD a p i))ᶜ :=
      ((double_f a).cov_iter t).mono
        (compl_subset_compl.2
          (by
            rintro _ ⟨k, -, rfl⟩
            have := cv_interior Mo (k + 1)
            rwa [Function.iterate_succ_apply] at this))
    obtain ⟨e, e1, e2⟩ := h1.isLocalHomeomorphOn z hi
    obtain ⟨i, hv⟩ := mem_iUnion.1 (show (f a)^[t] z ∈ ⋃ i, DD a p i from hz)
    obtain ⟨O, o1, o2, o3⟩ := Δ.iso i
    have hv' : g i ((g i).symm ((f a)^[t] z)) = (f a)^[t] z := (g i).apply_symm_apply _
    set y := (g i).symm ((f a)^[t] z) with hy
    have e3 : ∀ x, e x = (f a)^[t] x := fun x => (congrFun e2 x).symm
    have hQ : IsOpen (g i ⁻¹' (O ∩ e.target)) :=
      (o1.inter e.open_target).preimage (g i).continuous
    have hyQ : y ∈ g i ⁻¹' (O ∩ e.target) := by
      rw [mem_preimage, hv']; exact ⟨o2 hv, by rw [← e3]; exact e.map_source e1⟩
    obtain ⟨r, r1, r2⟩ := Metric.isOpen_iff.1 hQ y hyQ
    have eD : ∀ x, g i x ∈ DD a p i ↔ x ∈ closedBall (0 : ℂ) 1 := fun x => by
      rw [← Δ.im i]
      exact (g i).injective.mem_set_image
    have hyB : y ∈ ball y r ∩ closedBall (0 : ℂ) 1 :=
      ⟨mem_ball_self r1, (eD y).1 (by rw [hv']; exact hv)⟩
    refine
      ⟨e.source ∩ (f a)^[t] ⁻¹' (g i '' ball y r),
        inter_mem (e.open_source.mem_nhds e1)
          ((((g i).isOpenMap _ isOpen_ball).preimage hc).mem_nhds
            ⟨y, mem_ball_self r1, hv'⟩),
        fun w hw => ?_⟩
    obtain ⟨⟨w1, x, w2, w3⟩, w4⟩ := hw
    have hx : x ∈ ball y r ∩ closedBall (0 : ℂ) 1 :=
      ⟨w2, (eD x).1 (o3 ⟨(r2 w2).1, by rw [w3]; exact w4⟩)⟩
    have J :=
      (((convex_ball y r).inter (convex_closedBall 0 1)).isPathConnected ⟨y, hyB⟩).joinedIn
        y hyB x hx
    have hcont : ContinuousOn (fun x => e.symm (g i x)) (ball y r ∩ closedBall (0 : ℂ) 1) :=
      e.continuousOn_symm.comp (g i).continuous.continuousOn fun x hx => (r2 hx.1).2
    have J' := J.map hcont
    rw [hv', w3, ← e3, ← e3, e.left_inv e1, e.left_inv w1] at J'
    refine J'.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    change (f a)^[t] (e.symm (g i x)) ∈ ⋃ i, DD a p i
    rw [← e3, e.right_inv (r2 hx.1).2]; exact mem_iUnion.2 ⟨i, (eD x).2 hx.2⟩

/-- a connected part of `P^{-t}(D)` lies in one path component -/
lemma holes_pc (hS : Annul.Schoenflies) (hBJ : BasinJordan) (Mo : Height.Model a p) (t : ℕ)
    {E : Set ℂ} (hE : IsPreconnected E) (hED : E ⊆ DT a p t) {z w : ℂ} (hz : z ∈ E)
    (hw : w ∈ E) : JoinedIn (DT a p t) z w :=
  by
  classical
  have key : ∀ x ∈ E, ∃ N, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N ∩ DT a p t, JoinedIn (DT a p t) x y :=
    fun x hx => by
    obtain ⟨N, n1, n2⟩ := loc_pc hS hBJ Mo t (hED hx)
    obtain ⟨N', m1, m2, m3⟩ := _root_.mem_nhds_iff.1 n1
    exact ⟨N', m2, m3, fun y hy => n2 y ⟨m1 hy.1, hy.2⟩⟩
  choose! N n1 n2 n3 using key
  by_contra hne
  let A := {x ∈ E | JoinedIn (DT a p t) z x}
  let B := {x ∈ E | ¬JoinedIn (DT a p t) z x}
  obtain ⟨x, hx, hxA, hxB⟩ :=
    hE (⋃ x ∈ A, N x) (⋃ x ∈ B, N x) (isOpen_biUnion fun x hx => n1 x hx.1)
      (isOpen_biUnion fun x hx => n1 x hx.1)
      (fun x hx => by
        by_cases h : JoinedIn (DT a p t) z x
        · exact Or.inl (mem_iUnion₂.2 ⟨x, ⟨hx, h⟩, n2 x hx⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨x, ⟨hx, h⟩, n2 x hx⟩))
      ⟨z, hz, mem_iUnion₂.2 ⟨z, ⟨hz, JoinedIn.refl (hED hz)⟩, n2 z hz⟩⟩
      ⟨w, hw, mem_iUnion₂.2 ⟨w, ⟨hw, hne⟩, n2 w hw⟩⟩
  obtain ⟨u, hu, hu'⟩ := mem_iUnion₂.1 hxA
  obtain ⟨v, hv, hv'⟩ := mem_iUnion₂.1 hxB
  exact
    hv.2 ((hu.2.trans (n3 u hu.1 x ⟨hu', hED hx⟩)).trans (n3 v hv.1 x ⟨hv', hED hx⟩).symm)

variable {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {L : ZMod p → Set ℂ} {N : ℕ} {h k : ℂ → ℂ}
  {hh kk : ℕ → ℕ → ℂ → ℂ} {Tm : ℕ → ℕ → ℝ × ℂ → ℂ} {V W : ZMod p → Set ℂ}
  {φ Θ φ' Θ' : ZMod p → ℂ → ℂ}

/-- the disks of the model at time `t` -/
def Cm (a : ℂ) (V : ZMod p → Set ℂ) (t : ℕ) : Type :=
  { c : Set ℂ // ∃ y ∈ Side.GG (f a) V t, connectedComponentIn (Side.GG (f a) V t) y = c }

omit [NeZero p] in
lemma dt_mono (C : Surf.Cyc (f a) 0 (DD a p)) {s t : ℕ} (hs : s ≤ t) :
    DT a p s ⊆ DT a p t := fun z hz =>
  by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hz : (f a)^[s] z ∈ ⋃ i, DD a p i)
  have h1 : (f a)^[t - s] ((f a)^[s] z) ∈ ⋃ i, DD a p i := C.sub_Tn (t - s) j hj
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hs] at h1; exact h1

omit [NeZero p] in
/-- a disk contains one component of `P^{-t}(D)` -/
lemma cm_conn (S : Side (f a) 0 (DD a p) V φ Θ) (t : ℕ) (c : Cm a V t) :
    IsPreconnected (c.val ∩ DT a p t) :=
  by
  obtain ⟨_, y, hy, rfl⟩ := c
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hy : (f a)^[t] y ∈ ⋃ i, V i)
  change IsPreconnected (connectedComponentIn (Side.GG (f a) V t) y ∩ DT a p t)
  rw [S.comp_GG t hi]; exact (Surf.level S.B S.C S.N i t y hi).2.isPreconnected

omit [NeZero p] in
lemma cm_eq {t : ℕ} {c : Cm a V t} {z : ℂ} (hz : z ∈ c.val) :
    c.val = connectedComponentIn (Side.GG (f a) V t) z := by
  obtain ⟨_, y, hy, rfl⟩ := c; exact connectedComponentIn_eq hz

/-- the holes of time `s` are separated from the later ones -/
lemma dt_iso (S : Side (f a) 0 (DD a p) V φ Θ) {s t : ℕ} (hs : s ≤ t) :
    IsClosed (DT a p s) ∧ IsClosed (DT a p t \ DT a p s) :=
  by
  refine
    ⟨(isClosed_iUnion_of_finite fun i => (S.C.compact i).isClosed).preimage
        ((Prim.f_cont a).iterate s),
      ?_⟩
  have := (rest_closed S.B S.C S.N (t - s)).preimage ((Prim.f_cont a).iterate s)
  convert this using 1
  ext z
  simp only [Set.mem_sdiff, mem_preimage, DT, Surf.Tn, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hs]

/-- **The disks of the model.** -/
theorem mfam (S : Side (f a) 0 (DD a p) V φ Θ) {s t : ℕ} (hs : s ≤ t) :
    Fam univ (DT a p s) (DT a p t) (fun c : Cm a V t => c.val)
    where
  cell := by
    classical
    rintro ⟨_, y, hy, rfl⟩
    exact S.cell_GG t hy
  disj c c'
    hne :=
    disjoint_left.2 fun z hz hz' => hne (Subtype.ext ((cm_eq hz).trans (cm_eq hz').symm))
  sub _ := subset_univ _
  cov z hz := by
    have h1 := S.sub_GG t hz
    exact mem_iUnion.2 ⟨⟨_, z, h1, rfl⟩, mem_connectedComponentIn h1⟩
  mono := dt_mono S.C hs
  dich
    c := by
    obtain ⟨hc, hr⟩ := dt_iso S hs
    by_cases h1 : (c.val ∩ DT a p t ∩ DT a p s).Nonempty
    · refine
        Or.inr fun z hz =>
          AmpFinal.stay hc hr disjoint_sdiff_right (cm_conn S t c) (fun x hx => ?_) h1 hz
      by_cases h2 : x ∈ DT a p s
      exacts [Or.inl h2, Or.inr ⟨hx.2, h2⟩]
    · exact Or.inl (disjoint_left.2 fun z hz hz' => h1 ⟨z, ⟨hz, dt_mono S.C hs hz'⟩, hz'⟩)

omit [NeZero p] in
lemma cm_pc [NeZero p] (hS : Annul.Schoenflies) (hBJ : BasinJordan) (Mo : Height.Model a p)
    (S : Side (f a) 0 (DD a p) V φ Θ) {t : ℕ} (c : Cm a V t) :
    ∀ z ∈ c.val ∩ DT a p t, ∀ w ∈ c.val ∩ DT a p t, JoinedIn (c.val ∩ DT a p t) z w :=
  by
  intro z hz w hw
  obtain ⟨q, hq⟩ := holes_pc hS hBJ Mo t (cm_conn S t c) inter_subset_right hz hw
  refine ⟨q, fun u => ⟨?_, hq u⟩⟩
  rw [cm_eq hz.1]
  exact
    (isPreconnected_range q.continuous).subset_connectedComponentIn ⟨0, q.source⟩
      (by rintro _ ⟨u, rfl⟩; exact S.sub_GG t (hq u)) ⟨u, rfl⟩

variable (M : Mk a p F U L N h k hh kk Tm) (S : Sides a p F x₀ U L N V W φ Θ φ' Θ')
include M S

omit [NeZero p] in
/-- `h_{n,t}` takes the ends at `P^{-s}(D)` to the ends at `F^{-s}(𝒦)` -/
lemma endS {n s t : ℕ} (hn : n ≤ N) (hs : s ≤ t) (ht : t ≤ n) :
    ∀ O,
      IsOpen O →
        Surf.Tn F L s ⊆ O →
          ∃ O', IsOpen O' ∧ DT a p s ⊆ O' ∧ ∀ z ∈ O' \ DT a p t, hh n t z ∈ O :=
  fun O hO hE =>
  by
  obtain ⟨Q, q1, q2, q3⟩ := (cov_iter' S.s₁.B S.s₁.C s).small hO hE
  choose O' o1 o2 o3 using fun i =>
    M.labn (n - s) (by omega) (t - s) (by omega) i Q q1 ((subset_iUnion L i).trans q2)
  refine
    ⟨(f a)^[s] ⁻¹' ⋃ i, O' i, (isOpen_iUnion o1).preimage ((Prim.f_cont a).iterate s),
      preimage_mono (iUnion_mono o2), fun z hz => q3 ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz.1
  change F^[s] (hh n t z) ∈ Q
  rw [M.nat hn ht s hs z hz.2]
  exact o3 i _ ⟨hi, fun h => hz.2 (dt_mono S.s₀.C hs (mem_iUnion.2 ⟨i, h⟩))⟩

/-- `k_{n,t}` takes the ends at `F^{-s}(𝒦)` to the ends at `P^{-s}(D)` -/
lemma endS' {n s t : ℕ} (hn : n ≤ N) (hs : s ≤ t) (ht : t ≤ n) :
    ∀ O,
      IsOpen O →
        DT a p s ⊆ O →
          ∃ O',
            IsOpen O' ∧
              Surf.Tn F L s ⊆ O' ∧ ∀ z ∈ O' ∩ (F^[n] ⁻¹' U \ Surf.Tn F L t), kk n t z ∈ O :=
  fun O hO hE =>
  by
  obtain ⟨Q, q1, q2, q3⟩ := (cov_iter' S.s₀.B S.s₀.C s).small hO hE
  choose O' o1 o2 o3 using fun i =>
    M.labk S (n := n - s) (t := t - s) (by omega) (by omega) i Q q1
      ((subset_iUnion (DD a p) i).trans q2)
  refine
    ⟨F^[s] ⁻¹' ⋃ i, O' i, (isOpen_iUnion o1).preimage (S.s₁.B.cont.iterate s),
      preimage_mono (iUnion_mono o2), fun z hz => q3 ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz.1
  change (f a)^[s] (kk n t z) ∈ Q
  rw [M.natk hn ht hs hz.2.1 hz.2.2]
  exact o3 i _ ⟨hi, fun h => hz.2.2 ((Mk.it_Tn hs z).1 (S.s₁.sub_Tn (t - s) i h))⟩

/-- **The core of `cut` and `whole`, for the marking of Lemma 2.6**: `γ` is a path at time `s`
that is the chain of the paths `Λ` at time `t`. The class of `γ` at time `s` is a concatenation of
the classes of
the paths of `Λ` that are not trivial at time `t`. -/
theorem mk_core (hS : Annul.Schoenflies) (hBJ : BasinJordan) (Mo : Height.Model a p)
    (hM : Malnormal) (hp : 2 ≤ p) {n s t : ℕ} (hn : n ≤ N) (hs : s ≤ t) (ht : t ≤ n) {ι : Type*}
    {Wo : ι → Set ℂ}
    (Φ : Fam (F^[n] ⁻¹' U) (Surf.Tn F L s) (Surf.Tn F L t) Wo) (hth : Thin (Surf.Tn F L t) Wo)
        {Λ : List (ℝ → ℂ)} {i : ι} {γ : ℝ → ℂ} (hc : Ch (F^[n] ⁻¹' U) (Surf.Tn F L s)
        (Surf.Tn F L t) Wo Λ i γ)
    (hi : ¬ Disjoint (Wo i) (Surf.Tn F L s)) (hL : ∀ γ, Λ = [γ] → ¬ OTriv (F^[n] ⁻¹' U)
        (Surf.Tn F L t) γ) {xs : List C(unitInterval, ℂ)} (hxs : List.Forall₂ (Rd (kk n t)
        (DT a p t)) (nt (F^[n] ⁻¹' U) (Surf.Tn F L t) Λ) xs)
    {y : C(unitInterval, ℂ)} (hy : Rd (kk n s) (DT a p s) γ y) : ∃ b, AmpFinal.Conc (DT a p t \ DT
        a p s) xs b ∧ AmpFinal.Hom (DT a p s) b y := by
  have hC := S.s₀.C
  have Ls : ∀ t, Lands (DT a p t) := lands hS hBJ Mo hC
  have T : Two (F^[n] ⁻¹' U) (Surf.Tn F L s) (Surf.Tn F L t) (DT a p s) (DT a p t)
      Wo (fun c : Cm a V t => c.val) (hh n t) (kk n t) :=
    ⟨Φ, mfam S.s₀ hs, M.idn n hn t ht, hth, cm_pc hS hBJ Mo S.s₀, endS' M S hn hs ht,
        endS M S hn hs ht⟩
  obtain ⟨δ, b, d1, d2, d3, d4, d5, d6⟩ := T.core_old hc hi hL hxs
  refine ⟨b, d4, ?_⟩
  -- `δ` avoids the later holes, so its class at time `s` can be read at time `t`
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hδ : OPath (Surf.Tn F L (s + j)) δ := ⟨d1.cont, fun u hu => (d2 u hu).2, fun O hO hE =>
      d1.src O hO (Φ.mono.trans hE), fun O hO hE => d1.tgt O hO (Φ.mono.trans hE)⟩
  obtain ⟨x, hx⟩ := Rd.exists_ (M.idn n hn _ ht) (Ls _) hδ fun u hu => (d2 u hu).1
  have hx' := M.fill_all S hM hp Ls hn d1 (fun u hu => (d2 u hu).1) j ht (fun u hu => (d2 u hu).2)
      hx
  have h1 : AmpFinal.Hom (DT a p s) y x := Rd.same (M.idn n hn s (by omega)) (Ls s) d3 hy hx'
  -- `x` and `b` are two readings of `δ`
  obtain ⟨q1, q2⟩ := dt_iso S.s₀ hs
  have hiso : Iso (DT a p s) (DT a p (s + j)) := iso_of_closed (dt_mono hC hs) q1 q2
  have hr := d6.right
  obtain ⟨G, g1, g2, g3⟩ := hx.hom
  have g4 := g1.narrow hiso (Beg.congr (fun O hO hE => hr.src O hO hE) fun u hu => (g2 u hu).symm)
      (Beg.congr (fun O hO hE => hr.flip.src O hO hE) fun u hu => (g2 _ (io hu)).symm)
  exact ((Ls s).uniq b x d5 hx'.proper (d6.trans ⟨G, g4, g2, g3⟩)).trans h1.symm

end Model
end MLC.AlignCut
