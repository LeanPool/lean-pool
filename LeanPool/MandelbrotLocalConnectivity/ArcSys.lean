/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArcSysG
public import LeanPool.MandelbrotLocalConnectivity.ArcSysF
public import LeanPool.MandelbrotLocalConnectivity.CoverA
public import LeanPool.MandelbrotLocalConnectivity.KahnTreeA2

/-! # The last step of [Kah06, Lemma 5.4] without simultaneous minimal position

`MLC/KahnTreeB.lean` proves the field `last` of `AlignM.KahnTree` from `ArcSystem`, a statement on
arcs disjoint from a system of arcs, in our own words. Here the case that is used is proved: the
system
consists of the rays at the finitely many boundary angles of the disks. The only new hypothesis is
`CoverFacts.PlaneUnif` (uniformization of plane domains).

Let `P` be the universal covering of the complement of the disks `D` and `Ψ` the uniformization of
the complement of the tree.

* `linked` (`ArcSysB`) uses the winding number `no_link` (`ArcSysA`) to obstruct a
  homotopy that separates an arc and a ray whose lifts cross once.
* `same_ends` and `hom_of_lifts` give homotopies for arcs with the same lifted ends.
* `Rays.fin_lines` gives finiteness of lifted rays meeting a compact set.
* `Rays.dich` joins two components over the collar with at most one ray crossing.
* `Rays.main` gives the alternative for an arc, which yields the field `last`.

Neither that the arc is simple nor that it is not trivial is used in the alternative. -/

public section

open Set Filter Topology Metric
open scoped unitInterval
open MLC.Thurston (z)

namespace MLC.ArcSys
open MLC.Prim MLC.AlignM
open MLC.AmpFinal (Proper Hom Dj Trivial Sys)
open MLC.KahnTreeB

/-! ## 12. Homotopies on the sphere -/

section Sphere
variable {D : Set ℂ} {K : ℝ × ℝ → Sph}

lemma ni_K (hK : LHtp (Fs D) K) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : K (s, t) ≠ OnePoint.infty := fun h =>
  hK.avoid s hs t ht (h ▸ infty_Fs)

lemma dn_K (hK : LHtp (Fs D) K) : ContinuousOn (fun q => dn (K q)) (Icc 0 1 ×ˢ Ioo 0 1) :=
  dn_cont.comp (hK.cont.mono (prod_mono_right Ioo_subset_Icc_self)) fun _ hq => ni_K hK hq.1 hq.2

lemma av_K (hK : LHtp (Fs D) K) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : dn (K (s, t)) ∉ D := fun h =>
  hK.avoid s hs t ht (by rw [← coe_dn (ni_K hK hs ht)]; exact coe_Fs.2 h)

/-- an end on the disks stays there -/
lemma stay_D (hD : IsCompact D) {g : ℝ → Sph} (hg : ContinuousOn g (Icc 0 1))
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Fs D) :
    (g 0 ∈ ((↑) '' D : Set Sph) → ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ ((↑) '' D : Set Sph)) ∧
      (g 0 = OnePoint.infty → ∀ s ∈ Icc (0 : ℝ) 1, g s = OnePoint.infty) :=
  by
  have hc : IsClosed ((↑) '' D : Set Sph) := OnePoint.isClosed_image_coe.2 ⟨hD.isClosed, hD⟩
  have hd : Disjoint ((↑) '' D : Set Sph) { OnePoint.infty } := by
    rw [Set.disjoint_singleton_right]; exact OnePoint.infty_notMem_image_coe
  have hp : IsPreconnected (g '' Icc 0 1) := isPreconnected_Icc.image _ hg
  have hs : g '' Icc 0 1 ⊆ ((↑) '' D : Set Sph) ∪ { OnePoint.infty } := by
    rintro _ ⟨s, hs, rfl⟩; exact hF s hs
  refine
    ⟨fun h s hs' =>
      AmpFinal.stay hc OnePoint.isClosed_infty hd hp hs ⟨_, ⟨0, i0, rfl⟩, h⟩ ⟨s, hs', rfl⟩,
      fun h s hs' => ?_⟩
  exact
    AmpFinal.stay OnePoint.isClosed_infty hc hd.symm hp (by rwa [union_comm])
      ⟨_, ⟨0, i0, rfl⟩, h⟩ ⟨s, hs', rfl⟩

lemma tube_D (hK : LHtp (Fs D) K) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, K (s, c) ∈ ((↑) '' D : Set Sph)) {O : Set ℂ} (hO : IsOpen O)
    (hDO : D ⊆ O) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, |t - c| < δ → dn (K (s, t)) ∈ O :=
  by
  obtain ⟨δ, d1, d2⟩ :=
    tube hK.cont hc (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO) fun s hs =>
      image_mono hDO (h s hs)
  refine ⟨δ, d1, fun s hs t ht hd => ?_⟩
  obtain ⟨w, hw, e⟩ := d2 s hs t (Ioo_subset_Icc_self ht) hd
  have h2 := coe_dn (ni_K hK hs ht)
  rw [← e] at h2 ⊢; exact OnePoint.coe_injective h2 ▸ hw

/-- a homotopy of arcs between the disks, in the plane -/
lemma ohtp_of (hD : IsCompact D) (hK : LHtp (Fs D) K) (h0 : K (0, 0) ∈ ((↑) '' D : Set Sph))
    (h1 : K (0, 1) ∈ ((↑) '' D : Set Sph)) : OHtp D fun q => dn (K q) :=
  by
  have k0 :=
    (stay_D hD (g := fun s => K (s, 0)) (hK.cont.comp (by fun_prop) fun s hs => ⟨hs, i0⟩)
          hK.zero).1
      h0
  have k1 :=
    (stay_D hD (g := fun s => K (s, 1)) (hK.cont.comp (by fun_prop) fun s hs => ⟨hs, i1⟩)
          hK.one).1
      h1
  refine ⟨dn_K hK, fun s hs t ht => av_K hK hs ht, fun O hO hDO => ?_, fun O hO hDO => ?_⟩
  · obtain ⟨δ, d1, d2⟩ := tube_D hK i0 k0 hO hDO
    exact ⟨δ, d1, fun s hs t ht hd => d2 s hs t ht (by rwa [sub_zero, abs_of_pos ht.1])⟩
  · obtain ⟨δ, d1, d2⟩ := tube_D hK i1 k1 hO hDO
    exact
      ⟨δ, d1, fun s hs t ht hd =>
        d2 s hs t ht (by rwa [abs_sub_comm, abs_of_pos (by linarith [ht.2])])⟩

/-- a homotopy of arcs from the disks to `∞`, in the plane -/
lemma vo_of (hD : IsCompact D) (hK : LHtp (Fs D) K) (h0 : K (0, 0) ∈ ((↑) '' D : Set Sph))
    (h1 : K (0, 1) = OnePoint.infty) : VO D fun q => dn (K q) :=
  by
  have k0 :=
    (stay_D hD (g := fun s => K (s, 0)) (hK.cont.comp (by fun_prop) fun s hs => ⟨hs, i0⟩)
          hK.zero).1
      h0
  have k1 :=
    (stay_D hD (g := fun s => K (s, 1)) (hK.cont.comp (by fun_prop) fun s hs => ⟨hs, i1⟩)
          hK.one).2
      h1
  refine ⟨dn_K hK, fun s hs t ht => av_K hK hs ht, fun O hO hDO => ?_, fun R => ?_⟩
  · obtain ⟨δ, d1, d2⟩ := tube_D hK i0 k0 hO hDO
    exact ⟨δ, d1, fun s hs t ht hd => d2 s hs t ht (by rwa [sub_zero, abs_of_pos ht.1])⟩
  · obtain ⟨δ, d1, d2⟩ :=
      tube hK.cont i1 (O := ((↑) '' closedBall (0 : ℂ) R : Set Sph)ᶜ)
        (OnePoint.isClosed_image_coe.2
            ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).isOpen_compl
        fun s hs => by rw [k1 s hs]; exact OnePoint.infty_notMem_image_coe
    refine ⟨δ, d1, fun s hs t ht hd => ?_⟩
    by_contra! h
    exact
      d2 s hs t (Ioo_subset_Icc_self ht)
        (by rwa [abs_sub_comm, abs_of_pos (by linarith [ht.2])])
        ⟨_, mem_closedBall_zero_iff.2 h, coe_dn (ni_K hK hs ht)⟩

end Sphere

/-! ## 13. The theorem on horizontal arcs -/

section Last
variable {a : ℂ} {p : ℕ} [NeZero p] {φ : Set ℂ → ℂ → ℂ} (M : Prim.Model a p φ)
  (H : Height.Model a p) (hJ : JordanFact) (hAF : ArcFact)
include M H hJ hAF

/-- every disk has a boundary angle -/
lemma ang_foot {Ψ : ℂ → ℂ} (X : Un (tree a p φ) Ψ) (hp : 2 ≤ p) (j : ZMod p) :
    ∃ θ ∈ frontier (ang Ψ (⋃ j, DD a p j)), Ψ (pt 0 θ) ∈ DD a p j :=
  by
  have hc : ∀ k, IsClosed (ang Ψ (DD a p k)) := fun k =>
    X.ang_closed (DD_cpt M H k).isClosed
  obtain ⟨x, h1, h2⟩ := (bdry_inf M H j).nonempty
  obtain ⟨θ₁, h3⟩ := front_ang X (front_T M hJ hAF (DD_sub _ h1) h2)
  obtain ⟨θ₂, h4⟩ := ang_ne M H hJ hAF X hp j
  have h5 : θ₁ ∈ ang Ψ (DD a p j) := by change Ψ (pt 0 θ₁) ∈ DD a p j; rw [h3]; exact h1
  obtain ⟨θ, hθ⟩ : (frontier (ang Ψ (DD a p j))).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨θ₁, h5⟩, fun h => h4 (h ▸ mem_univ _)⟩
  have hθ' : θ ∈ ang Ψ (DD a p j) := (hc j).frontier_subset hθ
  refine
    ⟨θ, ⟨subset_closure (show Ψ (pt 0 θ) ∈ _ from mem_iUnion.2 ⟨j, hθ'⟩), fun h => ?_⟩, hθ'⟩
  have hB : IsClosed (⋃ k ∈ {k | k ≠ j}, ang Ψ (DD a p k)) :=
    (toFinite _).isClosed_biUnion fun k _ => hc k
  refine
    hθ.2
      (mem_interior.2
        ⟨interior (ang Ψ (⋃ j, DD a p j)) ∩ (⋃ k ∈ {k | k ≠ j}, ang Ψ (DD a p k))ᶜ,
          fun η hη => ?_, isOpen_interior.inter hB.isOpen_compl, h, fun h' => ?_⟩)
  · have h6 : η ∈ ang Ψ (⋃ j, DD a p j) := interior_subset hη.1
    obtain ⟨k, hk⟩ := mem_iUnion.1 (show Ψ (pt 0 η) ∈ ⋃ j, DD a p j from h6)
    by_cases e : k = j
    · exact e ▸ hk
    · exact (hη.2 (mem_iUnion₂.2 ⟨k, e, hk⟩)).elim
  · obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 h'
    exact Set.disjoint_left.1 (DD_disj H hk) hk' hθ'

variable (hS : Annul.Schoenflies) (hBJ : BasinJordan) (hE : Annul.ExtRiemann)
  (hCar : CaraExt) (hJan : Fib.Janiszewski) (hU : CoverFacts.PlaneUnif)
include hS hBJ hE hCar hJan hU

/-- **[Kah06, Lemma 5.4, last step]**: the field `last` of `AlignM.KahnTree`, as `KahnTreeB.last`
but without the hypothesis `KahnTreeB.ArcSystem`.
Hypotheses, all ACCEPTED (references at their definitions): `JordanFact`, `ArcFact`,
`Annul.Schoenflies`, `BasinJordan`, `Annul.ExtRiemann`, `CaraExt`, `Fib.Janiszewski`,
`CoverFacts.PlaneUnif`. -/
theorem last (hp : 2 ≤ p) (b : C(I, Sph)) (hb : (sys hS hBJ a p φ H).HArc 0 b)
    (hd : ∀ γ, (sys hS hBJ a p φ H).VArc 0 γ → (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ (sys hS hBJ a p φ H).T)
        → Dj ((sys hS hBJ a p φ H).Fl 0) b γ) :
    (sys hS hBJ a p φ H).Aligned 0 b := by
  obtain ⟨Ψ, hol, X⟩ := un_exists_hol hE hCar (KahnTree.tree_compact M hJ hAF) (KahnTree.tree_conn
      M hJ hAF) (tree_full M H hJ hAF)
    ((bdry_inf M H 0).mono (inter_subset_left.trans (DD_sub 0))).nontrivial (KahnTree.tree_lc
        M hJ hAF)
  set 𝒟 : Set ℂ := ⋃ j, DD a p j with h𝒟
  have hDT : 𝒟 ⊆ tree a p φ := fun w hw => Or.inl hw
  have hDcp : IsCompact 𝒟 := isCompact_iUnion fun i => DD_cpt M H i
  have hDc := hDcp.isClosed
  have hF : (sys hS hBJ a p φ H).Fl 0 = Fs 𝒟 := Fs_eq (φ := φ) hS hBJ H
  have hDl : (sys hS hBJ a p φ H).Dl 0 = (↑) '' 𝒟 := Dl_eq (φ := φ) hS hBJ H
  have ni : ∀ {x : Sph}, x ∈ (sys hS hBJ a p φ H).Dl 0 → x ≠ OnePoint.infty := fun h h' => by
    rw [hDl] at h; obtain ⟨w, -, rfl⟩ := h; exact OnePoint.coe_ne_infty w h'
  -- the arc in the plane
  have hpr : Proper _ b := hb.1
  have hni : ∀ t, b t ≠ OnePoint.infty := fun t => by
    by_cases t0 : t = 0
    · rw [t0]; exact ni hb.2.1
    by_cases t1 : t = 1
    · rw [t1]; exact ni hb.2.2.1
    exact fun h => hpr.2.2 t t0 t1 (h ▸ infty_Fl hS hBJ a p φ H 0)
  let β : C(I, ℂ) := ⟨fun t => dn (b t), dn_cont.comp_continuous b.continuous hni⟩
  have hβ : ∀ t, ((β t : ℂ) : Sph) = b t := fun t => coe_dn (hni t)
  have hβ' : inc.comp β = b := ContinuousMap.ext hβ
  have hpre : inc ⁻¹' (sys hS hBJ a p φ H).Fl 0 = 𝒟 := by rw [hF]; ext w; exact coe_Fs
  have hDm : ∀ t, b t ∈ (sys hS hBJ a p φ H).Dl 0 → β t ∈ 𝒟 := fun t h => by
    rw [← hβ, hDl] at h; obtain ⟨w, hw, h⟩ := h; exact OnePoint.coe_injective h ▸ hw
  have pβ : Proper 𝒟 β := ⟨hDm 0 hb.2.1, hDm 1 hb.2.2.1, fun t t0 t1 h => hpr.2.2 t t0 t1 (by
      rw [hF, ← hβ]; exact coe_Fs.2 h)⟩
  -- the rays and the universal covering
  obtain ⟨g, Δ⟩ := exists_disks hS hBJ H
  obtain ⟨C, _, N, e, ϑ, r, Z⟩ := Δ.collar
  have hconn : IsPreconnected 𝒟ᶜ := (tree_full M H hJ hAF).subset_closure (compl_subset_compl.2
      hDT) fun w hw => by
    by_cases h : w ∈ tree a p φ
    · have := off_front M H hJ hAF h hw; rw [frontier_eq_closure_inter_closure] at this; exact
        this.2
    · exact subset_closure h
  have hnt : (𝒟ᶜᶜ : Set ℂ).Nontrivial := by
    rw [compl_compl]; exact ((bdry_inf M H 0).mono (inter_subset_left.trans (subset_iUnion _
        0))).nontrivial
  have hne : (𝒟ᶜ : Set ℂ).Nonempty := ⟨Ψ (pt 1 0), fun h => X.out _ (show (0 : ℝ)
      < 1 from one_pos) (hDT h)⟩
  obtain ⟨P, hP⟩ := hU 𝒟ᶜ hDc.isOpen_compl ⟨hne, hconn⟩ hnt
  set Θ := frontier (ang Ψ 𝒟) with hΘ
  have hfoot : ∀ θ ∈ Θ, Ψ (pt 0 θ) ∈ 𝒟 := fun θ hθ => (X.ang_closed hDc).frontier_subset hθ
  have hper : ∀ θ ∈ Θ, ∀ n : ℤ, θ + n * (2 * Real.pi) ∈ Θ := fun θ hθ n => by
    have h1 := X.ang_closed (C := 𝒟) hDc
    rw [hΘ, h1.frontier_eq] at hθ ⊢
    exact ⟨(X.ang_per n).2 hθ.1, fun h => hθ.2 ((X.int_per n).1 h)⟩
  have hfin : (Θ ∩ Icc 0 (2 * Real.pi)).Finite := bd_fin M H hJ hAF X hJan
  obtain ⟨O, o1, o2, o3⟩ := Z.nhd 1 one_pos
  obtain ⟨κ, κ0, κ1, κ2, κ3⟩ := exists_kappa X hDT hper hfin hfoot o1 o2 fun w hw => (o3 w hw).1
  have Y : Rays (tree a p φ) 𝒟 N Ψ P Θ κ := ⟨X, hol, hDT, hDcp, hP, hper, hfin, κ0, κ1, κ2, hfoot,
      κ3⟩
  rcases Y.main Z hconn (foot_path Δ Z X (fun j => ang_foot M H hJ hAF X hp j) κ0 κ3) pβ with ⟨β₁,
      q1, q2, q3⟩ | ⟨θ, hθ, hlink⟩
  · -- the arc avoids the rays: push it into the tree
    have hom1 : Hom 𝒟 β β₁ := Z.hom_of_ohom pβ q1 q2
    have It : ∀ t : I, t ≠ 0 → t ≠ 1 → (t : ℝ) ∈ Ioo (0 : ℝ) 1 := fun t h0 h1 => ⟨lt_of_le_of_ne
        t.property.1 fun h => h0 (Subtype.ext h.symm), lt_of_le_of_ne t.property.2 fun h => h1
            (Subtype.ext h)⟩
    have b1 : Hom ((sys hS hBJ a p φ H).Fl 0) b (inc.comp β₁) := by
      rw [← hpre] at hom1; have := AmpFinal.Hom.map inc hom1; rwa [hβ'] at this
    rcases X.retract hDc hDT (b := β₁) q1.1 q1.2.1 q1.2.2 (fun θ hθ x hx t t0 t1 h => by
        refine q3 t (It t t0 t1) ?_
        rw [op_coe, h]; exact ⟨θ, hθ, x, hx, rfl⟩) with ⟨K, k0, k1, k2⟩ | ⟨a', a1, a2⟩
    · refine (hb.2.2.2.1 (AmpFinal.triv_congr b1 ⟨inc.comp K, fun t => ?_, fun s hs => ?_,
        fun t => ?_⟩)).elim
      · rw [ContinuousMap.comp_apply, k0]; rfl
      · have h := k1 s hs; rw [← hpre] at h; exact h
      · have h := k2 t; rw [← hpre] at h; exact h
    · refine ⟨inc.comp a', b1.trans ?_, fun t _ _ => ⟨_, a2 t, rfl⟩⟩
      rw [← hpre] at a1; exact AmpFinal.Hom.map inc a1
  · -- a ray that cannot be avoided
    exfalso
    have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, rad Ψ θ t ∉ tree a p φ := fun t ht => X.out _ (q_pos ht)
    have hv := rad_VA X hDT (hfoot θ hθ)
    obtain ⟨b₁, c₁, h2, h3, h4⟩ := hd _ (varc_off M H hJ hAF hS hBJ X hp hv h1) fun t t0 t1 => by
      have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne t.property.1 fun h => t0 (Subtype.ext h.symm),
          lt_of_le_of_ne t.property.2 fun h => t1 (Subtype.ext h)⟩
      rw [va_of hv ht.2]
      rintro ⟨w, hw, hw'⟩
      exact h1 t ht (OnePoint.coe_injective hw' ▸ hw)
    rw [hF] at h2 h3
    obtain ⟨Kb, k1, k2, k3⟩ := Hom.toLHtp h2
    obtain ⟨Kc, l1, l2, l3⟩ := Hom.toLHtp h3
    have ob := ohtp_of hDcp k1 (by rw [k2, op_zero, ← hDl]; exact hb.2.1)
        (by rw [k2, op_one, ← hDl]; exact hb.2.2.1)
    have oc := vo_of hDcp l1 (by rw [l2, op_zero, va_zero]; exact ⟨_, hv.zero, rfl⟩) (by rw [l2,
        op_one, va_one])
    obtain ⟨t, ht, u, hu, hh⟩ := hlink _ ⟨_, ob, fun t ht => by rw
      [k2, op_of ⟨ht.1.le, ht.2.le⟩, op_of ⟨ht.1.le, ht.2.le⟩]; rfl,
      fun _ _ => rfl⟩ _ oc fun t ht => by
      rw [l2, op_of ⟨ht.1.le, ht.2.le⟩, va_of hv (by exact ht.2), dn_coe]; rfl
    have h5 : Kb (1, t) = Kc (1, u) := by rw [← coe_dn (ni_K k1
        i1 ht), ← coe_dn (ni_K l1 i1 hu)]; exact congrArg _ hh
    rw [k3, l3] at h5
    exact Set.disjoint_left.1 h4 ⟨_, rfl⟩ (by rw [op] at h5; rw [h5]; exact ⟨_, rfl⟩)

end Last

/--
**The facts of [Kah06, Section 4]**, as `KahnFinal.kahnFact` but with the uniformization theorem
for plane domains in the place of `KahnTreeB.ArcSystem`. All hypotheses are ACCEPTED (textbook)
statements.
-/
theorem kahnFact (hS : Annul.Schoenflies) (hBJ : BasinJordan) (hJ : Prim.JordanFact)
    (hAF : Prim.ArcFact) (hE : Annul.ExtRiemann) (hCar : KahnTreeB.CaraExt)
    (hJan : Fib.Janiszewski) (hU : CoverFacts.PlaneUnif) : KahnFact hS hBJ :=
  fun _ _ _ _ H hp M =>
  { vert := KahnTreeB.vert M H hJ hAF hS hBJ hE hCar hJan hp
    last := last M H hJ hAF hS hBJ hE hCar hJan hU hp
    ends_ne := KahnTree.ends_ne hS hBJ M H hJ hAF
    blocks := KahnTree.blocks hS hBJ M H hJ hAF
    dist := fun l _ x hx ha => KahnTree.dist hS hBJ M H hJ hAF l x hx ha }

end MLC.ArcSys
