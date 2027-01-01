/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverJ

/-! ## 20. Classes of segments upstairs and downstairs -/

@[expose] public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)

/-- the translates of `C` by multiples of `k` -/
def orbk (k : ℕ) (C : Set ℂ) : Set ℂ := {z | ∃ m : ℤ, z + k * m ∈ C}

/-- `G = g ∘ vp`, and the annular covers `Q D` of the intermediate surface at the disks `D`. -/
structure Mid {ι X Isl : Type} [TopologicalSpace X] (Y : Geo ι X Isl) (Disk : Type) where
  /-- The projection from the surface to the intermediate plane. -/
  vp : X → ℂ
  /-- The covering map from the intermediate plane to the base plane. -/
  g : ℂ → ℂ
  vp_cont : Continuous vp
  g_cov : IsCoveringMapOn g Y.CVᶜ
  G_eq : ∀ x, Y.G x = g (vp x)
  /-- The index of the base disk under each intermediate disk. -/
  ov : Disk → ι
  /-- The set of points in an intermediate disk. -/
  dset : Disk → Set ℂ
  dset_disj : ∀ D D' z, z ∈ dset D → z ∈ dset D' → D = D'
  /-- The intermediate disk under each island of the covering surface. -/
  down : Isl → Disk
  ov_down : ∀ I, ov (down I) = Y.own I
  vp_ile : ∀ I x, x ∈ Y.ile I → vp x ∈ dset (down I)
  /-- The annular cover at each disk of the intermediate plane. -/
  Q : Disk → ℂ → ℂ
  /-- The positive period of each intermediate annular cover. -/
  k : Disk → ℕ
  Q_cont : ∀ D, ContinuousOn (Q D) (S (Y.h (ov D)))
  g_Q : ∀ D, ∀ z ∈ S (Y.h (ov D)), g (Q D z) = Y.P (ov D) z
  Q_surj : ∀ D, ∀ x ∈ dset D, ∀ z ∈ S Y.t₀, g x = Y.P (ov D) z → ∃ m : ℤ, Q D (z + m) = x
  k_min : ∀ D, ∀ z ∈ S Y.t₀, ∀ w ∈ S Y.t₀, Q D z = Q D w → ∃ m : ℤ, w = z + k D * m

namespace Geo
variable {ι X Isl : Type} [TopologicalSpace X] (Y : Geo ι X Isl)

lemma comp_add {i : ι} {z : ℂ} (hz : z ∈ Y.Pr i) (m : ℤ) :
    z + m ∈ Y.Pr i ∧
      ∀ w ∈ connectedComponentIn (Y.Pr i) z,
        w + m ∈ connectedComponentIn (Y.Pr i) (z + m) :=
  by
  have h1 : ∀ w ∈ Y.Pr i, w + m ∈ Y.Pr i := fun w hw =>
    ⟨add_S hw.1 m, by obtain ⟨j, hj⟩ := hw.2; exact ⟨j, by rwa [Y.P_int i w hw.1 m]⟩⟩
  refine ⟨h1 z hz, fun w hw => ?_⟩
  have h2 : IsPreconnected ((fun w : ℂ => w + m) '' connectedComponentIn (Y.Pr i) z) :=
    isPreconnected_connectedComponentIn.image _ (by fun_prop)
  exact
    h2.subset_connectedComponentIn ⟨z, mem_connectedComponentIn hz, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact h1 u (connectedComponentIn_subset _ _ hu))
      ⟨w, hw, rfl⟩

lemma orb_add {i : ι} {z : ℂ} (hz : z ∈ Y.Pr i) (k : ℕ) (m : ℤ) :
    orbk k (connectedComponentIn (Y.Pr i) (z + k * m)) =
      orbk k (connectedComponentIn (Y.Pr i) z) :=
  by
  have key :
    ∀ z ∈ Y.Pr i,
      ∀ m : ℤ,
        orbk k (connectedComponentIn (Y.Pr i) z) ⊆
          orbk k (connectedComponentIn (Y.Pr i) (z + k * m)) :=
    by
    rintro z hz m u ⟨n, hn⟩
    refine ⟨n + m, ?_⟩
    have := (Y.comp_add hz (k * m)).2 _ hn
    push_cast at this ⊢
    convert this using 1; ring
  refine Subset.antisymm ?_ (key z hz m)
  have h1 := (Y.comp_add hz (k * m)).1
  have := key (z + k * m) (by simpa using h1) (-m)
  convert this using 3; push_cast; ring

/-- the lift of a homotopy with ends in islands -/
theorem lift_hom {i : ι} {φ : ℂ → X} (h : Y.Lf i φ) {I J : Isl}
    (hI : ∀ z ∈ S Y.t₀, φ z ∈ Y.ile I) {a a' : unitInterval → X}
    (H : Hom (Y.arch.S ∅) (Y.arch.isle I) (Y.arch.isle J) a a') {z₀ : ℂ} (hz : z₀.im = Y.t)
    (e : φ z₀ = a 0) :
    ∃ ψ ψ' : unitInterval → ℂ,
      Continuous ψ ∧
        Continuous ψ' ∧
          (∀ y, ψ y ∈ S (Y.h i)) ∧
            (∀ y, ψ' y ∈ S (Y.h i)) ∧
              (∀ y, φ (ψ y) = a y) ∧
                (∀ y, φ (ψ' y) = a' y) ∧
                  ψ 0 = z₀ ∧
                    (ψ' 0).im = Y.t ∧
                      ψ 1 ∈ Y.Pr i ∧
                        ψ' 1 ∈ Y.Pr i ∧
                          connectedComponentIn (Y.Pr i) (ψ 1) =
                            connectedComponentIn (Y.Pr i) (ψ' 1) :=
  by
  obtain ⟨F, k1, k2, k3, k4, k5, k6⟩ := H.exists_map
  obtain ⟨L, l1, l2, l3, l4⟩ :
    ∃ L : unitInterval × unitInterval → ℂ,
      Continuous L ∧ (∀ a, L a ∈ S (Y.h i)) ∧ (∀ a, φ (L a) = F a) ∧ L (0, 0) = z₀ :=
    by
    let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
    have hpr : Continuous pr := continuous_projIcc
    have hpr' : ∀ x : unitInterval, pr (x : ℝ) = x := fun x => projIcc_val _ x
    have hz' : pr 0 = 0 := hpr' 0
    obtain ⟨L, l1, l2, l3, l4⟩ :=
      h.lift (A := ℝ × ℝ) (f := fun q => F (pr q.1, pr q.2)) (k1.comp (by fun_prop))
        (fun q => Y.S0_base (k2 _)) (a₀ := (0, 0)) (Y.S₂ i (Y.line_S hz))
        (by simp only [hz', e, k5])
    exact
      ⟨fun q => L (q.1, q.2), by fun_prop, fun q => l2 _, fun q => by rw [l3, hpr', hpr'],
        l4⟩
        -- the bottom stays at the height `t`
  have hi : Y.own I = i := by
    have h1 := hI z₀ (Y.line_S hz)
    exact
      Y.ile_own h1
        (by rw [h.2 _ (Y.S₂ i (Y.line_S hz))]; exact Y.V_W le_rfl i (Y.P_V (Y.line_S hz)))
  have hbot : ∀ s, (L (s, 0)).im = Y.t :=
    by
    have h1 : ∀ s, (L (s, 0)).im = Y.t ∨ Y.t₀ ≤ (L (s, 0)).im := fun s =>
      by
      have h2 := k3 s
      rw [← l3] at h2
      have h3 : Y.P i (L (s, 0)) ∈ Y.Vb Y.t (Y.own I) := h.2 _ (l2 (s, 0)) ▸ h2.2
      rcases Y.not_low (l2 _) h3 with h4 | h4
      · refine .inl (le_antisymm h4.2 ?_)
        exact (Y.lf_S0 h ⟨(l2 _).1, h4.2.trans_lt Y.t_lt'⟩).1 (by rw [l3]; exact k2 _)
      · exact .inr h4
    have hc : IsPreconnected (range fun s : unitInterval => (L (s, 0)).im) :=
      isPreconnected_range (by fun_prop)
    intro s
    refine (h1 s).resolve_right fun h2 => ?_
    have h3 : (Y.t + Y.t₀) / 2 ∈ range fun s : unitInterval => (L (s, 0)).im :=
      hc.ordConnected.out ⟨0, rfl⟩ ⟨s, rfl⟩
        ⟨by change (L (0, 0)).im ≤ _; rw [l4, hz]; linarith [Y.t_lt'], by
          change _ ≤ (L (s, 0)).im; linarith [Y.t_lt']⟩
    obtain ⟨s', hs'⟩ := h3
    have h4 := Y.t_lt'
    simp only at hs'
    rcases h1 s' with h5 | h5 <;> rw [hs'] at h5 <;> linarith
  have htop : ∀ s, L (s, 1) ∈ Y.Pr i := fun s =>
    ⟨l2 _, Y.own J, by
      have h2 := k4 s
      rw [← l3] at h2
      have h3 : Y.P i (L (s, 1)) ∈ Y.Vb Y.t (Y.own J) := h.2 _ (l2 (s, 1)) ▸ h2.2
      exact Y.Vb_V (by linarith [Y.t_pos]) _ h3⟩
  refine
    ⟨fun y => L (0, y), fun y => L (1, y), by fun_prop, by fun_prop, fun y => l2 _, fun y =>
      l2 _, fun y => (l3 _).trans (k5 y), fun y => (l3 _).trans (k6 y), l4, hbot 1, htop 0,
      htop 1, ?_⟩
  have hc : IsPreconnected (range fun s : unitInterval => L (s, 1)) :=
    isPreconnected_range (by fun_prop)
  exact
    connectedComponentIn_eq
      (hc.subset_connectedComponentIn ⟨0, rfl⟩ (by rintro _ ⟨s, rfl⟩; exact htop s)
        ⟨1, rfl⟩)

end Geo

namespace Mid
variable {ι X Isl : Type} [TopologicalSpace X] {Y : Geo ι X Isl} {Disk : Type} (N : Mid Y Disk)

/--
a lift of the annular cover of `U` at an island is a lift of the annular cover of the intermediate
surface
-/
lemma down_Lf {I : Isl} {φ : ℂ → X} (h : Y.Lf (Y.own I) φ)
    (hI : ∀ z ∈ S Y.t₀, φ z ∈ Y.ile I) :
    ∃ m : ℤ, ∀ z ∈ S (Y.h (Y.own I)), N.vp (φ z) = N.Q (N.down I) (z + m) :=
  by
  have h0 := Geo.S_ne Y.t₀_pos
  have hi := N.ov_down I
  obtain ⟨m, hm⟩ :=
    N.Q_surj (N.down I) _ (N.vp_ile I _ (hI _ h0)) _ h0
      (by rw [← N.G_eq, h.2 _ (Y.S₂ _ h0), hi])
  refine ⟨m, ?_⟩
  refine
    Surf.lift_unique N.g_cov (Geo.convex_S _).isPreconnected
      (N.vp_cont.comp_continuousOn h.1) (g₂ := fun z => N.Q (N.down I) (z + m))
      ((N.Q_cont (N.down I)).comp (by fun_prop) fun z hz => by
        rw [hi]
        exact Geo.add_S hz m)
      (fun z hz => ?_) (fun z hz => ?_) (Y.S₂ _ h0) hm.symm
  · show N.g (N.vp _) = N.g _
    rw [← N.G_eq, h.2 z hz, N.g_Q _ _ (by rw [hi]; exact Geo.add_S hz m), hi,
      Y.P_int _ z hz]
  · show N.g (N.vp _) ∈ _
    rw [← N.G_eq]; exact Y.off _

/-- `O` is the class downstairs of the path `a` that starts at the island `I` -/
def Dn (I : Isl) (a : unitInterval → X) (O : Set ℂ) : Prop :=
  ∃ ψ : unitInterval → ℂ,
    Continuous ψ ∧
      (∀ y, ψ y ∈ S (Y.h (Y.own I))) ∧
        (ψ 0).im = Y.t ∧
          (∀ y, N.Q (N.down I) (ψ y) = N.vp (a y)) ∧
            ψ 1 ∈ Y.Pr (Y.own I) ∧
              O = orbk (N.k (N.down I)) (connectedComponentIn (Y.Pr (Y.own I)) (ψ 1))

lemma Dn.unique {I : Isl} {a : unitInterval → X} {O O' : Set ℂ} (h : N.Dn I a O)
    (h' : N.Dn I a O') : O = O' :=
  by
  obtain ⟨ψ, a1, a2, a3, a4, a5, rfl⟩ := h
  obtain ⟨ψ', b1, b2, b3, b4, b5, rfl⟩ := h'
  have hi := N.ov_down I
  obtain ⟨m, hm⟩ := N.k_min _ _ (Y.line_S a3) _ (Y.line_S b3) ((a4 0).trans (b4 0).symm)
  obtain ⟨hP, hc⟩ := Y.P_cov (Y.own I)
  have key : ∀ y, ψ' y = ψ y + N.k (N.down I) * m :=
    by
    have h2 : ∀ y, ψ y + N.k (N.down I) * m ∈ S (Y.h (Y.own I)) := fun y => by
      simpa using Geo.add_S (a2 y) (N.k (N.down I) * m)
    have h1 :=
      hc.eq_of_comp_eq (A := unitInterval) (g₁ := fun y => ⟨ψ' y, b2 y⟩) (g₂ := fun y =>
        ⟨ψ y + N.k (N.down I) * m, h2 y⟩) (b1.subtype_mk _)
        ((a1.add continuous_const).subtype_mk _)
        (by
          funext y
          refine Subtype.ext ?_
          change Y.P _ (ψ' y) = Y.P _ (ψ y + N.k (N.down I) * m)
          have h3 := Y.P_int (Y.own I) (ψ y) (a2 y) (N.k (N.down I) * m)
          push_cast at h3
          have h4 := N.g_Q (N.down I); rw [hi] at h4
          rw [h3, ← h4 _ (a2 y), ← h4 _ (b2 y), a4, b4])
        0 (Subtype.ext hm)
    exact fun y => congrArg Subtype.val (congrFun h1 y)
  rw [key 1, Y.orb_add a5]

/-- **The class downstairs depends only on the class upstairs.** -/
lemma exists_Dn {I J : Isl} {a a' : unitInterval → X}
    (H : Hom (Y.arch.S ∅) (Y.arch.isle I) (Y.arch.isle J) a a') :
    ∃ O, N.Dn I a O ∧ N.Dn I a' O :=
  by
  have h0 : a 0 ∈ Y.arch.isle I ∧ a 0 ∈ Y.arch.S ∅ :=
    by
    obtain ⟨F, k1, k2, k3, k4, k5, k6⟩ := H.exists_map
    exact ⟨k5 0 ▸ k3 0, k5 0 ▸ k2 _⟩
  obtain ⟨φ, hφ, hI, z₀, hz, e⟩ := Y.bdry_Lf h0.1 h0.2
  obtain ⟨ψ, ψ', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := Y.lift_hom hφ hI H hz e
  obtain ⟨m, hm⟩ := N.down_Lf hφ hI
  have key :
    ∀ (ψ : unitInterval → ℂ) (a : unitInterval → X),
      Continuous ψ →
        (∀ y, ψ y ∈ S (Y.h (Y.own I))) →
          (∀ y, φ (ψ y) = a y) →
            (ψ 0).im = Y.t →
              ψ 1 ∈ Y.Pr (Y.own I) →
                N.Dn I a
                  (orbk (N.k (N.down I))
                    (connectedComponentIn (Y.Pr (Y.own I)) (ψ 1 + m))) :=
    fun ψ a d1 d2 d3 d4 d5 =>
    ⟨fun y => ψ y + m, by fun_prop, fun y => Geo.add_S (d2 y) m, by simpa using d4, fun y =>
      by rw [← hm _ (d2 y), d3], (Y.comp_add d5 m).1, rfl⟩
  refine ⟨_, key ψ a c1 c3 c5 (by rw [c7, hz]) c9, ?_⟩
  have e2 :
    connectedComponentIn (Y.Pr (Y.own I)) (ψ 1 + m) =
      connectedComponentIn (Y.Pr (Y.own I)) (ψ' 1 + m) :=
    connectedComponentIn_eq ((Y.comp_add c9 m).2 _ (c11 ▸ mem_connectedComponentIn c10))
  rw [e2]; exact key ψ' a' c2 c4 c6 c8 c10

end Mid

/-! ## 21. Oriented classes of segments upstairs -/

/-- paths in `Σ°` with ends in islands -/
def Pth {X Isl : Type} [TopologicalSpace X] (A : Arch X Isl) : Type :=
  { a : C(unitInterval, X) //
    (∀ y, a y ∈ A.S ∅) ∧ (∃ I, a 0 ∈ A.isle I) ∧ ∃ I, a 1 ∈ A.isle I }

section USeg
variable {X Isl : Type} [TopologicalSpace X] [T2Space X] {A : Arch X Isl}

omit [T2Space X] in
lemma Pth.seq (a : Pth A) : Seq A a.val a.val := by
  obtain ⟨a, h1, ⟨I, h2⟩, J, h3⟩ := a; exact ⟨I, J, Hom.refl a.continuous h1 h2 h3⟩

/-- homotopy with ends sliding in the islands -/
instance Pth.setoid (A : Arch X Isl) : Setoid (Pth A) :=
  ⟨fun a b => Seq A a.val b.val, ⟨Pth.seq, Seq.symm, Seq.trans⟩⟩

/--
**Oriented classes of segments of `Σ°`**; `inr I` is the class of all escaping segments that start
at the island `I`.
-/
def USeg (A : Arch X Isl) : Type :=
  Quotient (Pth.setoid A) ⊕ Isl

omit [T2Space X] in
lemma Seq.src {a b : unitInterval → X} (h : Seq A a b) {I : Isl} (hI : a 0 ∈ A.isle I) :
    b 0 ∈ A.isle I := by
  obtain ⟨I', J', h⟩ := h
  obtain ⟨F, k1, k2, k3, k4, k5, k6⟩ := h.exists_map
  obtain rfl := A.disj _ _ _ hI (k5 0 ▸ k3 0); exact k6 0 ▸ k3 1

omit [T2Space X] in
lemma Seq.tgt {a b : unitInterval → X} (h : Seq A a b) {I : Isl} (hI : a 1 ∈ A.isle I) :
    b 1 ∈ A.isle I := by
  obtain ⟨I', J', h⟩ := h
  obtain ⟨F, k1, k2, k3, k4, k5, k6⟩ := h.exists_map
  obtain rfl := A.disj _ _ _ hI (k5 1 ▸ k4 0); exact k6 1 ▸ k4 1

/-- the class of a path -/
def cl (a : Pth A) : USeg A := .inl (Quotient.mk _ a)

omit [T2Space X] in
lemma cl_eq {a b : Pth A} : cl a = cl b ↔ Seq A a.val b.val :=
  ⟨fun h => Quotient.exact (Sum.inl.inj h), fun h => congrArg Sum.inl (Quotient.sound h)⟩

omit [T2Space X] in
lemma USeg.cases (s : USeg A) : (∃ a, s = cl a) ∨ ∃ I, s = .inr I := by
  rcases s with q | I
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep q; exact .inl ⟨a, rfl⟩
  · exact .inr ⟨I, rfl⟩

/-- initial island -/
def USeg.src : USeg A → Isl
  | .inl q => q.out.property.2.1.choose
  | .inr I => I

/-- final island -/
def USeg.tgt : USeg A → Option Isl
  | .inl q => some q.out.property.2.2.choose
  | .inr _ => none

omit [T2Space X] in
lemma src_cl {a : Pth A} {I : Isl} (h : a.val 0 ∈ A.isle I) : (cl a).src = I := by
  have h0 : a ≈ (Quotient.mk (Pth.setoid A) a).out := Quotient.exact (Quotient.out_eq _).symm
  have h1 : Seq A a.val (Quotient.mk (Pth.setoid A) a).out.val := h0
  exact A.disj _ _ _ (Quotient.mk (Pth.setoid A) a).out.property.2.1.choose_spec (h1.src h)

omit [T2Space X] in
lemma tgt_cl {a : Pth A} {I : Isl} (h : a.val 1 ∈ A.isle I) : (cl a).tgt = some I := by
  have h0 : a ≈ (Quotient.mk (Pth.setoid A) a).out := Quotient.exact (Quotient.out_eq _).symm
  have h1 : Seq A a.val (Quotient.mk (Pth.setoid A) a).out.val := h0
  exact congrArg some (A.disj _ _ _ (Quotient.mk (Pth.setoid A) a).out.property.2.2.choose_spec
      (h1.tgt h))

/-- the reversed path -/
def Pth.rev (a : Pth A) : Pth A :=
  ⟨a.val.comp ⟨unitInterval.symm, by fun_prop⟩, fun y => a.property.1 _,
      by simpa using a.property.2.2, by
    simpa using a.property.2.1⟩

/-- reversal of the orientation; escaping classes are not changed -/
def USeg.rev : USeg A → USeg A
  | .inl q => .inl (Quotient.map Pth.rev (fun _ _ h => Seq.flip h) q)
  | .inr I => .inr I

omit [T2Space X] in
lemma rev_cl (a : Pth A) : (cl a).rev = cl a.rev := rfl

variable {M : Type} [Group M] [MulAction M X] [MulAction M Isl]

/-- a group of symmetries -/
structure Act (A : Arch X Isl) (M : Type) [Group M] [MulAction M X] [MulAction M Isl] :
    Prop where
  cont : ∀ σ : M, Continuous fun x : X => σ • x
  sym :
    ∀ σ : M,
      ∀ h : Continuous fun x : X => σ • x,
        ∀ h' : Continuous fun x : X => σ⁻¹ • x,
          Sym A (⟨MulAction.toPerm σ, h, h'⟩ : X ≃ₜ X) (MulAction.toPerm σ)

namespace Act
variable (W : Act A M)
include W

/-- the homeomorphism -/
def homeo (σ : M) : X ≃ₜ X := ⟨MulAction.toPerm σ, W.cont σ, W.cont σ⁻¹⟩
omit [T2Space X] in
lemma sym' (σ : M) : Sym A (W.homeo σ) (MulAction.toPerm σ) := W.sym σ _ _

omit [T2Space X] in
lemma isle (σ : M) {I : Isl} {x : X} : σ • x ∈ A.isle (σ • I) ↔ x ∈ A.isle I := (W.sym' σ).isle I x

omit [T2Space X] in
lemma S0 (σ : M) {x : X} (h : x ∈ A.S ∅) : σ • x ∈ A.S ∅ := by
  have := (W.sym' σ).image_S ∅
  rw [image_empty] at this; rw [← this]; exact ⟨x, h, rfl⟩

/-- the image of a path -/
def pth (σ : M) (a : Pth A) : Pth A :=
  ⟨(⟨_, W.cont σ⟩ : C(X, X)).comp a.val, fun y => W.S0 σ (a.property.1 y),
    by
      obtain ⟨I, h⟩ := a.property.2.1
      exact ⟨_, (W.isle σ).2 h⟩,
    by
      obtain ⟨I, h⟩ := a.property.2.2
      exact ⟨_, (W.isle σ).2 h⟩⟩

/-- the action on classes -/
@[instance_reducible] def useg : MulAction M (USeg A) where
  smul σ s := match s with
    | .inl q => .inl (Quotient.map (W.pth σ) (fun _ _ h => (W.sym' σ).seq h) q)
    | .inr I => .inr (σ • I)
  one_smul s := by
    rcases s.cases with ⟨a, rfl⟩ | ⟨I, rfl⟩
    · change cl (W.pth 1 a) = cl a
      congr 1; exact Subtype.ext (ContinuousMap.ext fun y => one_smul M _)
    · change Sum.inr ((1 : M) • I) = Sum.inr I; rw [one_smul]
  mul_smul σ τ s := by
    rcases s.cases with ⟨a, rfl⟩ | ⟨I, rfl⟩
    · change cl (W.pth (σ * τ) a) = cl (W.pth σ (W.pth τ a))
      congr 1; exact Subtype.ext (ContinuousMap.ext fun y => mul_smul σ τ _)
    · change Sum.inr ((σ * τ) • I) = Sum.inr (σ • τ • I); rw [mul_smul]

omit [T2Space X] in
lemma smul_rev (σ : M) (s : USeg A) : W.useg.smul σ s.rev = (W.useg.smul σ s).rev := by
  rcases s.cases with ⟨a, rfl⟩ | ⟨I, rfl⟩
  · change cl (W.pth σ a.rev) = cl (W.pth σ a).rev; rfl
  · rfl

end Act
end USeg
end MLC.SCov
