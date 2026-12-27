/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfacePairB
public import LeanPool.MandelbrotLocalConnectivity.Chains
public import LeanPool.MandelbrotLocalConnectivity.KahnTreeB

/-! # Arcs and rays, part C

Part of the proof in `MLC/ArcSys.lean` (see the table there): the structure `Rays` and the lifts
of the rays; a compact set meets finitely many of them (`Rays.fin_lines`).
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.ArcSys
open MLC.AlignM MLC.Cusp
open MLC.ArmLoop (lift_eq mem_ball1)
open MLC.KahnTreeB (Un pt pt_cont pt_shift shift_ex)

/-! ## 6. Rays and their lifts -/

/-- the right half-plane -/
def Hf : Set ℂ := {ζ | 0 < ζ.re}
lemma Hf_open : IsOpen Hf := isOpen_lt continuous_const continuous_re
lemma Hf_convex : Convex ℝ Hf := convex_halfSpace_re_gt 0

/--
The disks `D` in the tree `T`, the uniformization `Ψ` of the complement of `T`, the universal
covering `P` of the complement of `D`, and the angles `Θ` of finitely many rays that land on `D`;
`κ` is smaller than the gaps, and the corners at the feet of the rays of size `κ` lie in the
collar `N`.
-/
structure Rays (T D N : Set ℂ) (Ψ P : ℂ → ℂ) (Θ : Set ℝ) (κ : ℝ) : Prop where
  X : Un T Ψ
  diff : DifferentiableOn ℂ Ψ Hf
  DT : D ⊆ T
  cpt : IsCompact D
  univ : Univ Dᶜ P
  per : ∀ θ ∈ Θ, ∀ n : ℤ, θ + n * (2 * Real.pi) ∈ Θ
  fin : (Θ ∩ Icc 0 (2 * Real.pi)).Finite
  pos : 0 < κ
  lt_pi : κ < Real.pi
  gap : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, |θ - θ'| ≤ κ → θ = θ'
  foot : ∀ θ ∈ Θ, Ψ (pt 0 θ) ∈ D
  near : ∀ θ ∈ Θ, ∀ x ∈ Ioc 0 κ, ∀ η, |η - θ| ≤ κ → Ψ (pt x η) ∈ N \ D

/-- a lift of the uniformization to the disk -/
structure St (P Ψ χ : ℂ → ℂ) : Prop where
  cont : ContinuousOn χ Hf
  maps : MapsTo χ Hf (ball 0 1)
  lift : ∀ ζ ∈ Hf, P (χ ζ) = Ψ ζ

/-- the rays -/
def RR (Ψ : ℂ → ℂ) (Θ : Set ℝ) : Set ℂ := {w | ∃ θ ∈ Θ, ∃ x : ℝ, 0 < x ∧ Ψ (pt x θ) = w}
/-- the complement of the lifted rays -/
def Free (P Ψ : ℂ → ℂ) (Θ : Set ℝ) : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ P z ∉ RR Ψ Θ}
/-- a lifted ray -/
def line (χ : ℂ → ℂ) (θ : ℝ) : Set ℂ := {z | ∃ x : ℝ, 0 < x ∧ χ (pt x θ) = z}
/-- the lifted rays -/
def IsLine (P Ψ : ℂ → ℂ) (Θ : Set ℝ) (ℓ : Set ℂ) : Prop := ∃ χ θ, St P Ψ χ ∧ θ ∈ Θ ∧ ℓ = line χ θ

lemma pt_Hf {x θ : ℝ} (hx : 0 < x) : pt x θ ∈ Hf := hx

lemma St.join {P Ψ χ : ℂ → ℂ} (h : St P Ψ χ) {K S : Set ℂ} (hK : Convex ℝ K) (hKH : K ⊆ Hf)
    (hS : ∀ ζ ∈ K, χ ζ ∈ S) {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) : JoinedIn S (χ a) (χ b) :=
  (((hK.isPathConnected ⟨a, ha⟩).image' (h.cont.mono hKH)).joinedIn _ ⟨a, ha, rfl⟩ _
        ⟨b, hb, rfl⟩).mono
    (by rintro _ ⟨ζ, hζ, rfl⟩; exact hS ζ hζ)

section
variable {T D N : Set ℂ} {Ψ P : ℂ → ℂ} {Θ : Set ℝ} {κ : ℝ} (Y : Rays T D N Ψ P Θ κ)
include Y

lemma Rays.avoid {ζ : ℂ} (h : ζ ∈ Hf) : Ψ ζ ∉ D := fun h' => Y.X.out ζ h (Y.DT h')

lemma Rays.injOn (η : ℝ) : InjOn Ψ {ζ | ζ ∈ Hf ∧ |ζ.im - η| < Real.pi} := fun a ha b hb h =>
  by
  have h1 := abs_lt.1 ha.2; have h2 := abs_lt.1 hb.2
  obtain ⟨k1, k2⟩ :=
    Y.X.inj' (x := a.re) (x' := b.re) (θ := a.im) (θ' := b.im) ha.1 hb.1 (by linarith)
      (by linarith) h
  exact Complex.ext k1 k2

omit Y in
lemma strip_open (η c : ℝ) : IsOpen {ζ : ℂ | ζ ∈ Hf ∧ |ζ.im - η| < c} := by
  have h : IsOpen {ζ : ℂ | |ζ.im - η| < c} := isOpen_lt (by fun_prop) continuous_const
  exact Hf_open.inter h

lemma Rays.deriv_ne {ζ : ℂ} (h : ζ ∈ Hf) : deriv Ψ ζ ≠ 0 :=
  Koebe.deriv_ne_zero_of_injOn (strip_open ζ.im Real.pi) (Y.diff.mono fun _ h => h.1)
    (Y.injOn ζ.im) ⟨h, by simpa using Real.pi_pos⟩

lemma Rays.st_diff {χ : ℂ → ℂ} (h : St P Ψ χ) : DifferentiableOn ℂ χ Hf :=
  Surf.holo_of_comp Hf_open isOpen_ball h.cont h.maps Y.univ.diff Y.diff
    (fun _ hz => Y.deriv_ne hz) h.lift

lemma Rays.st_inj {χ : ℂ → ℂ} (h : St P Ψ χ) (η : ℝ) :
    InjOn χ {ζ | ζ ∈ Hf ∧ |ζ.im - η| < Real.pi} := fun a ha b hb e =>
  Y.injOn η ha hb (by rw [← h.lift a ha.1, ← h.lift b hb.1, e])

lemma Rays.st_exists {ζ z : ℂ} (hζ : ζ ∈ Hf) (hz : z ∈ ball (0 : ℂ) 1) (e : P z = Ψ ζ) :
    ∃ χ, St P Ψ χ ∧ χ ζ = z :=
  by
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    Y.univ.lift_convex Y.cpt.isClosed.isOpen_compl Hf_convex Y.diff.continuousOn
      (fun ζ h => Y.avoid h) hζ (mem_ball1.1 hz) e
  exact ⟨G, ⟨g1, fun ζ h => mem_ball1.2 (g2 ζ h), g3⟩, g4⟩

lemma Rays.st_eq {χ χ' : ℂ → ℂ} (h : St P Ψ χ) (h' : St P Ψ χ') {ζ : ℂ} (hζ : ζ ∈ Hf)
    (e : χ ζ = χ' ζ) : ∀ w ∈ Hf, χ w = χ' w :=
  lift_eq Hf_convex.isPreconnected h.cont h'.cont
    (fun _ ht => Y.univ.inj_near (mem_ball1.1 (h.maps ht)))
    (fun t ht => by rw [h.lift t ht, h'.lift t ht]) hζ e

lemma Rays.st_shift {χ : ℂ → ℂ} (h : St P Ψ χ) (n : ℤ) :
    St P Ψ fun ζ => χ (ζ + n * (2 * Real.pi * I)) :=
  by
  have m : ∀ ζ ∈ Hf, ζ + n * (2 * Real.pi * I) ∈ Hf := fun ζ hζ =>
    by
    have : (ζ + n * (2 * Real.pi * I)).re = ζ.re := by simp
    simpa [Hf, this] using hζ
  exact
    ⟨h.cont.comp (by fun_prop) m, fun ζ hζ => h.maps (m ζ hζ), fun ζ hζ => by
      rw [h.lift _ (m ζ hζ), Y.X.per]⟩

lemma Rays.mem_RR {ζ : ℂ} (h : ζ ∈ Hf) : Ψ ζ ∈ RR Ψ Θ ↔ ζ.im ∈ Θ := by
  constructor
  · rintro ⟨θ, hθ, x, hx, e⟩
    obtain ⟨n, hn⟩ := Y.X.inj _ _ h (pt_Hf hx) e.symm
    rw [← pt_shift] at hn
    have : ζ.im = θ + n * (2 * Real.pi) := congrArg Complex.im hn
    rw [this]; exact Y.per θ hθ n
  · exact fun h' => ⟨ζ.im, h', ζ.re, h, rfl⟩

lemma Rays.closed : IsClosed (RR Ψ Θ ∪ D) :=
  by
  have e :
    RR Ψ Θ ∪ D = (⋃ θ ∈ Θ ∩ Icc 0 (2 * Real.pi), (fun x : ℝ => Ψ (pt x θ)) '' Ici 0) ∪ D :=
    by
    ext w; constructor
    · rintro (⟨θ, hθ, x, hx, rfl⟩ | h)
      · obtain ⟨n, h1, h2⟩ := shift_ex (2 * Real.pi) θ
        refine
          Or.inl
            (mem_iUnion₂.2
              ⟨θ + n * (2 * Real.pi), ⟨Y.per θ hθ n, by linarith, h1⟩, x, hx.le,
                Y.X.per' x θ n⟩)
      · exact Or.inr h
    · rintro (h | h)
      · obtain ⟨θ, ⟨hθ, -⟩, x, hx, rfl⟩ := mem_iUnion₂.1 h
        have hx : (0 : ℝ) ≤ x := hx
        rcases hx.eq_or_lt with h | h
        · exact Or.inr (h ▸ Y.foot θ hθ)
        · exact Or.inl ⟨θ, hθ, x, h, rfl⟩
      · exact Or.inr h
  rw [e]
  refine (Y.fin.isClosed_biUnion fun θ hθ => ?_).union Y.cpt.isClosed
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨B, hB⟩ := Y.X.bdd (‖w‖ + 1)
  have hc : IsCompact ((fun x : ℝ => Ψ (pt x θ)) '' Icc 0 (max B 0)) :=
    isCompact_Icc.image_of_continuousOn
      (Y.X.cont.comp
        (pt_cont.comp (by fun_prop : Continuous fun x : ℝ => (x, θ))).continuousOn
        fun x hx => hx.1)
  have h1 : w ∈ closure ((fun x : ℝ => Ψ (pt x θ)) '' Icc 0 (max B 0)) :=
    by
    rw [mem_closure_iff_nhds] at hw ⊢
    intro t ht
    obtain ⟨v, ⟨h2, h3⟩, x, hx, rfl⟩ := hw _ (inter_mem ht (ball_mem_nhds w one_pos))
    refine ⟨_, h2, x, ⟨hx, ?_⟩, rfl⟩
    rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with h | h
    · rw [← h]; exact le_max_right _ _
    · refine (hB (pt x θ) (pt_Hf h) ?_).trans (le_max_left _ _)
      rw [mem_ball_iff_norm] at h3
      have := norm_add_le (Ψ (pt x θ) - w) w
      rw [sub_add_cancel] at this; dsimp only at h3; linarith
  rw [hc.isClosed.closure_eq] at h1
  exact image_mono Icc_subset_Ici_self h1

lemma Rays.free_open : IsOpen (Free P Ψ Θ) := by
  have e : Free P Ψ Θ = ball 0 1 ∩ P ⁻¹' (RR Ψ Θ ∪ D)ᶜ := by
    ext z; constructor
    · exact fun h => ⟨h.1, fun h' => h'.elim h.2 (Y.univ.maps h.1)⟩
    · exact fun h => ⟨h.1, fun h' => h.2 (Or.inl h')⟩
  rw [e]; exact Y.univ.diff.continuousOn.isOpen_inter_preimage isOpen_ball Y.closed.isOpen_compl

lemma Rays.st_free {χ : ℂ → ℂ} (h : St P Ψ χ) {ζ : ℂ} (hζ : ζ ∈ Hf) : χ ζ ∈ Free P Ψ Θ ↔ ζ.im ∉ Θ
    := by
  rw [← Y.mem_RR hζ, ← h.lift ζ hζ]; exact ⟨fun h => h.2, fun h' => ⟨h.maps hζ, h'⟩⟩

lemma Rays.exists_line {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h : z ∉ Free P Ψ Θ) :
    ∃ χ θ, ∃ x : ℝ, St P Ψ χ ∧ θ ∈ Θ ∧ 0 < x ∧ χ (pt x θ) = z :=
  by
  have h1 : P z ∈ RR Ψ Θ := by by_contra h'; exact h ⟨hz, h'⟩
  obtain ⟨θ, hθ, x, hx, e⟩ := h1
  obtain ⟨χ, c1, c2⟩ := Y.st_exists (pt_Hf hx) hz e.symm
  exact ⟨χ, θ, x, c1, hθ, hx, c2⟩

lemma Rays.line_eq {χ χ' : ℂ → ℂ} {θ θ' : ℝ} (h : St P Ψ χ) (h' : St P Ψ χ') {z : ℂ}
    (hz : z ∈ line χ θ) (hz' : z ∈ line χ' θ') : line χ θ = line χ' θ' :=
  by
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨x', hx', e⟩ := hz'
  have e' : Ψ (pt x' θ') = Ψ (pt x θ) := by
    rw [← h'.lift _ (pt_Hf hx'), ← h.lift _ (pt_Hf hx), e]
  obtain ⟨n, hn⟩ := Y.X.inj _ _ (pt_Hf hx') (pt_Hf hx) e'
  have hk :=
    Y.st_eq h (Y.st_shift h' n) (pt_Hf hx) (by rw [← hn]; exact e.symm)
  have hθ : θ' = θ + n * (2 * Real.pi) := by rw [← pt_shift] at hn; exact congrArg Complex.im hn
  have : ∀ y : ℝ, 0 < y → χ (pt y θ) = χ' (pt y θ') := fun y hy => by
    rw [hk _ (pt_Hf hy), hθ, pt_shift]
  ext v;
  exact
    ⟨fun ⟨y, hy, k⟩ => ⟨y, hy, (this y hy).symm.trans k⟩, fun ⟨y, hy, k⟩ =>
      ⟨y, hy, (this y hy).trans k⟩⟩

lemma Rays.near_open {χ : ℂ → ℂ} (h : St P Ψ χ) (θ : ℝ) :
    IsOpen (χ '' {ζ | ζ ∈ Hf ∧ |ζ.im - θ| < κ}) :=
  by
  have hs : {ζ : ℂ | ζ ∈ Hf ∧ |ζ.im - θ| < κ} ⊆ {ζ | ζ ∈ Hf ∧ |ζ.im - θ| < Real.pi} :=
    fun ζ hζ => ⟨hζ.1, hζ.2.trans Y.lt_pi⟩
  exact
    Chains.open_image (U := {ζ | ζ ∈ Hf ∧ |ζ.im - θ| < Real.pi})
      ((Y.st_diff h).mono fun _ h => h.1) (Y.st_inj h θ) (strip_open θ κ) hs

lemma Rays.line_sub_free {ℓ : Set ℂ} (h : IsLine P Ψ Θ ℓ) {z : ℂ} (hz : z ∈ ℓ) :
    z ∉ Free P Ψ Θ := by
  obtain ⟨χ, θ, h1, h2, rfl⟩ := h
  obtain ⟨x, hx, rfl⟩ := hz
  rw [Y.st_free h1 (pt_Hf hx)]; exact not_not.2 h2

lemma Rays.loc {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ {ℓ | IsLine P Ψ Θ ℓ ∧ (ℓ ∩ V).Nonempty}.Subsingleton :=
  by
  by_cases h : z ∈ Free P Ψ Θ
  · refine ⟨_, Y.free_open, h, fun ℓ hℓ => ?_⟩
    obtain ⟨h1, v, h2, h3⟩ := hℓ; exact (Y.line_sub_free h1 h2 h3).elim
  · obtain ⟨χ, θ, x, h1, h2, h3, rfl⟩ := Y.exists_line hz h
    have key :
      ∀ ℓ,
        IsLine P Ψ Θ ℓ ∧ (ℓ ∩ χ '' {ζ | ζ ∈ Hf ∧ |ζ.im - θ| < κ}).Nonempty → ℓ = line χ θ :=
      by
      rintro _ ⟨k, v, k1, ζ, ⟨k2, k3⟩, rfl⟩
      have k4 := Y.line_sub_free k k1
      rw [Y.st_free h1 k2, not_not] at k4
      have k5 := Y.gap _ k4 _ h2 k3.le
      obtain ⟨χ', θ', c1, c2, rfl⟩ := k
      exact Y.line_eq c1 h1 k1 ⟨ζ.re, k2, by rw [← k5]; rfl⟩
    exact
      ⟨_, Y.near_open h1 θ, ⟨_, ⟨pt_Hf h3, by simpa using Y.pos⟩, rfl⟩, fun ℓ hℓ ℓ' hℓ' =>
        (key ℓ hℓ).trans (key ℓ' hℓ').symm⟩

/-- a compact set meets finitely many lifted rays -/
lemma Rays.fin_lines {K : Set ℂ} (hK : IsCompact K) (hKb : K ⊆ ball 0 1) :
    {ℓ | IsLine P Ψ Θ ℓ ∧ (ℓ ∩ K).Nonempty}.Finite :=
  by
  choose! V v1 v2 v3 using fun z (hz : z ∈ ball (0 : ℂ) 1) => Y.loc hz
  obtain ⟨t, ht, ht'⟩ :=
    hK.elim_nhds_subcover V fun z hz => (v1 z (hKb hz)).mem_nhds (v2 z (hKb hz))
  refine (t.finite_toSet.biUnion fun z hz => (v3 z (hKb (ht z hz))).finite).subset ?_
  rintro ℓ ⟨h1, v, h2, h3⟩
  obtain ⟨z, hz, hv⟩ := mem_iUnion₂.1 (ht' h3)
  exact mem_iUnion₂.2 ⟨z, hz, h1, v, h2, hv⟩

end
end MLC.ArcSys
