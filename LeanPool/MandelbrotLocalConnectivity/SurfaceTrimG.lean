/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimE

/-! ## 16. Components of the preimage of the thin disks -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

lemma add_S {r : ℝ} {z : ℂ} (hz : z ∈ S r) (m : ℤ) : z + m ∈ S r := by simpa [S] using hz

open SegData (Pre)

/-- the component of the preimage of the thin disks -/
abbrev Cmp (h : ZMod p → ℝ) (K : ZMod p → Set ℂ) (P : ZMod p → ℂ → ℂ) (t : ℝ) (i : ZMod p)
    (z : ℂ) : Set ℂ :=
  connectedComponentIn (Pre h K P t i) z

/-- the orbit of a set under the multiples of `k` -/
def orb (k : ℕ) (C : Set ℂ) : Set ℂ := {z | ∃ m : ℤ, z + k * m ∈ C}

/-- the component over the final end of `α`, next to its ideal interval -/
def CC (E : D.Quads h P) (t : ℝ) (α : Fin D.m × Bool) : Set ℂ := E.M α '' S (2 * t)

section Comps
variable (T : Strips R U h P) {hn : (n : ZMod p) = 0} {t₀ η t : ℝ} (H : Fine R hn U h P t₀ η t)
include T H

omit [NeZero p] in
lemma Pre_dich {i : ZMod p} {z : ℂ} (hz : z ∈ Pre h K P t i) :
    z.im < 2 * t ∨ h i - η < z.im :=
  by
  obtain ⟨hzS, j, hj⟩ := hz
  rcases H.sep i j z hzS hj with h1 | h1
  · exact
      .inl
        ((T.low H.thin (by linarith [H.le_η, H.η_le, H.pos])
                ⟨hzS.1, by linarith [H.le_η, H.η_le, H.pos]⟩).1
            hj).2
  · exact .inr h1

omit [NeZero p] T in
lemma S_sub_Pre (i : ZMod p) : S (2 * t) ⊆ Pre h K P t i := fun z hz =>
  ⟨S_mono (by linarith [H.le_η, H.η_le, H.pos, H.thin.lt i]) hz, i, .inr ⟨z, hz, rfl⟩⟩

omit [NeZero p] H in
lemma Pre_add {i : ZMod p} {z : ℂ} (hz : z ∈ Pre h K P t i) (m : ℤ) : z + m ∈ Pre h K P t i :=
  ⟨add_S hz.1 m, hz.2.imp fun j hj => by rwa [T.P_int i hz.1]⟩

omit [NeZero p] H in
lemma Cmp_add_sub {i : ZMod p} {z w : ℂ} (hz : z ∈ Pre h K P t i) (m : ℤ)
    (hw : w ∈ Cmp h K P t i z) : w + m ∈ Cmp h K P t i (z + m) :=
  by
  have h1 : IsPreconnected ((fun w : ℂ => w + m) '' Cmp h K P t i z) :=
    isPreconnected_connectedComponentIn.image _ (by fun_prop)
  exact
    h1.subset_connectedComponentIn ⟨z, mem_connectedComponentIn hz, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact Pre_add T (connectedComponentIn_subset _ _ hu) m)
      ⟨w, hw, rfl⟩

omit [NeZero p] in
/-- the low part of the strip is a component -/
lemma Cmp_low {i : ZMod p} {z : ℂ} (hz : z ∈ S (2 * t)) : Cmp h K P t i z = S (2 * t) :=
  by
  refine
    Subset.antisymm ?_
      ((Strips.convex_S _).isPreconnected.subset_connectedComponentIn hz (S_sub_Pre H i))
  have h1 : Cmp h K P t i z ⊆ {z | z.im < 2 * t} :=
    by
    refine
      IsPreconnected.subset_left_of_subset_union (v := {z | h i - η < z.im})
        (isOpen_lt continuous_im continuous_const)
        (isOpen_lt continuous_const continuous_im) ?_
        (fun w hw => Pre_dich T H (connectedComponentIn_subset _ _ hw))
        ⟨z, mem_connectedComponentIn (S_sub_Pre H i hz), hz.2⟩
        isPreconnected_connectedComponentIn
    exact
      disjoint_left.2 fun w (hw : w.im < 2 * t) (hw' : h i - η < w.im) => by
        linarith [H.le_η, H.η_le, H.pos, H.thin.lt i]
  exact fun w hw => ⟨(connectedComponentIn_subset _ _ hw).1.1, h1 hw⟩

variable (E : D.Quads h P)

omit T H in
lemma M'_Pre {α : Fin D.m × Bool} {w : ℂ} (hw : w ∈ Pre h K P t (D.src α)) :
    E.M' α w ∈ Pre h K P t (D.tgt α) :=
  ⟨E.M'_mem α hw.1, by rw [E.P_M' α hw.1]; exact hw.2⟩

omit [NeZero p] T in
lemma S2 (i : ZMod p) : S (2 * t) ⊆ S (h i) := fun _ hz => (S_sub_Pre H i hz).1

omit T in
lemma mem_CC {α : Fin D.m × Bool} {w : ℂ} (hw : w ∈ S (h (D.src α))) :
    w ∈ CC E t α ↔ (E.M' α w).im < 2 * t :=
  by
  constructor
  · rintro ⟨z, hz, rfl⟩; rw [E.M'_M α (S2 H _ hz)]; exact hz.2
  · intro h1; exact ⟨E.M' α w, ⟨(E.M'_mem α hw).1, h1⟩, E.M_M' α hw⟩

omit T in
lemma CC_sub_Pre {α : Fin D.m × Bool} : CC E t α ⊆ Pre h K P t (D.src α) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨E.M_mem α (S2 H _ hz), D.tgt α, by rw [E.P_M α (S2 H _ hz)]; exact .inr ⟨z, hz, rfl⟩⟩

/-- `CC α` is a component -/
lemma Cmp_CC {α : Fin D.m × Bool} {w : ℂ} (hw : w ∈ CC E t α) :
    Cmp h K P t (D.src α) w = CC E t α :=
  by
  have hwP := CC_sub_Pre H E hw
  refine Subset.antisymm (fun u hu => ?_) ?_
  · have h1 : IsPreconnected (E.M' α '' Cmp h K P t (D.src α) w) :=
      isPreconnected_connectedComponentIn.image _
        ((E.cont_M' α).mono fun u hu => (connectedComponentIn_subset _ _ hu).1)
    have h2 : E.M' α w ∈ S (2 * t) := ⟨(E.M'_mem α hwP.1).1, (mem_CC H E hwP.1).1 hw⟩
    have h3 :=
      h1.subset_connectedComponentIn ⟨w, mem_connectedComponentIn hwP, rfl⟩ (F :=
        Pre h K P t (D.tgt α))
        (by rintro _ ⟨u, hu, rfl⟩; exact M'_Pre E (connectedComponentIn_subset _ _ hu))
        ⟨u, hu, rfl⟩
    have h4 := (Cmp_low T H (i := D.tgt α) h2).subset h3
    exact (mem_CC H E (connectedComponentIn_subset _ _ hu).1).2 h4.2
  · exact
      ((Strips.convex_S _).isPreconnected.image _
            ((E.cont_M α).mono (S2 H _))).subset_connectedComponentIn
        hw (CC_sub_Pre H E)

/-- outside `CC α` the points are far from the end of `α` -/
lemma high_CC {α : Fin D.m × Bool} {w : ℂ} (hw : w ∈ Pre h K P t (D.src α))
    (h1 : w ∉ CC E t α) : t₀ ≤ (E.M' α w).im :=
  by
  rcases Pre_dich T H (M'_Pre E hw) with h2 | h2
  · exact absurd ((mem_CC H E hw.1).2 h2) h1
  · linarith [H.le_η, H.η_le, H.pos, H.thin.lt (D.tgt α)]

omit T H in
lemma up_neBot {H : ℝ} (hH : 0 < H) (x : ℝ) : (𝓝[S H] ((x : ℂ) + H * I)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have e7 : closure (S H) = im ⁻¹' Icc 0 H := by
    rw [show S H = im ⁻¹' Ioo 0 H from rfl, Complex.closure_preimage_im, closure_Ioo hH.ne]
  rw [e7]; simp [hH.le]

/-- **The component determines the arc.** -/
lemma arc_unique {α β : Fin D.m × Bool} (hs : D.src α = D.src β) {w : ℂ} {m : ℤ}
    (h1 : w ∈ CC E t α) (h2 : w + m ∈ CC E t β) : α = β :=
  by
  by_contra hne
  have hh := T.pos (D.src α)
  have hwP := CC_sub_Pre H E h1
  have h3 : ∀ u ∈ CC E t α, u + m ∈ CC E t β := fun u hu =>
    by
    rw [← Cmp_CC T H E h1] at hu
    have h4 := Cmp_add_sub T hwP m hu
    rw [← Cmp_CC T H E h2, ← hs]; exact h4
  obtain ⟨x, hx1, hx2⟩ := exists_between (E.lt α)
  have h4 : x + m ∉ Icc (E.lo β) (E.hi β) := fun h5 =>
    by
    rw [← closure_Ioo (E.lt β).ne] at h5
    obtain ⟨y, hy1, hy2⟩ :=
      mem_closure_iff.1 h5 (Ioo (E.lo α + m) (E.hi α + m)) isOpen_Ioo
        ⟨by linarith, by linarith⟩
    have hdj := disjoint_left.1 (E.disj α β hs (-m) (.inl hne))
    refine @hdj (y - m) ⟨by linarith [hy1.1], by linarith [hy1.2]⟩ ⟨?_, ?_⟩ <;>
        push_cast <;>
      linarith [hy2.1, hy2.2]
  have e1 :=
    (E.top α x ⟨hx1, hx2⟩).eventually_lt_const (show (0 : ℝ) < 2 * t by linarith [H.pos])
  have e2 :=
    (E.out β _ h4).eventually_const_lt
      (show 2 * t < h (D.tgt β) by linarith [H.le_η, H.η_le, H.pos, H.thin.lt (D.tgt β)])
  have e3 :
    Tendsto (fun z : ℂ => z + m) (𝓝[S (h (D.src α))] ((x : ℂ) + h (D.src α) * I))
      (𝓝[S (h (D.src β))] (((x + m : ℝ) : ℂ) + h (D.src β) * I)) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => hs ▸ add_S hz m⟩
    have :
      Tendsto (fun z : ℂ => z + m) (𝓝 ((x : ℂ) + h (D.src α) * I))
        (𝓝 ((x : ℂ) + h (D.src α) * I + m)) :=
      (continuous_id.add continuous_const).tendsto _
    rw [← hs,
      show (((x + m : ℝ) : ℂ) + h (D.src α) * I) = (x : ℂ) + h (D.src α) * I + m by
        push_cast; ring]
    exact this.mono_left nhdsWithin_le_nhds
  have := up_neBot hh x
  obtain ⟨z, ⟨h5, h6⟩, hz⟩ :=
    ((e1.and (e3.eventually e2)).and eventually_mem_nhdsWithin).exists
  have h7 := h3 z ((mem_CC H E hz).2 h5)
  have h8 := (mem_CC H E (hs ▸ add_S hz m)).1 h7
  exact lt_asymm h8 h6

end Comps

/-! ## 17. The classes -/

open scoped Classical in
/-- the disk that contains `w` -/
def diskAt (R : Frame F x₀ K n) (w : ℂ) : Option R.Disk :=
  if h : ∃ Y : R.Disk, w ∈ Y.val.2 then some h.choose else none

omit [NeZero p] in
lemma diskAt_eq {w : ℂ} {Y : R.Disk} (h1 : w ∈ Y.val.2) : diskAt R w = some Y := by
  classical
  have h2 : ∃ Y : R.Disk, w ∈ Y.val.2 := ⟨Y, h1⟩
  rw [diskAt, dite_eq_left h2]; exact congrArg some (disk_unique h2.choose_spec h1)

namespace SegData
variable {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ} (Z : SegData R hn E t₀ η t)

open scoped Classical in
/-- final disk of a class -/
def sTgt (s : R.Disk × Option (Set ℂ)) : Option R.Disk :=
  s.2.bind fun O =>
    if h : ∃ z ∈ O, z ∈ Pre h K P t s.1.val.1 then diskAt R (Z.Q s.1 h.choose) else none

open scoped Classical in
/--
the oriented arc to which a class projects: the class of the lift is the ideal interval of a
translate of `α`
-/
def proj (s : R.Disk × Option (Set ℂ)) : Option (Fin D.m × Bool) :=
  s.2.bind fun O =>
    if h :
        ∃ α,
          D.src α = s.1.val.1 ∧
            ∃ m : ℤ, O = orb (Z.k s.1) ((fun z : ℂ => z + m) '' CC E t α) then
      some h.choose
    else none

@[simp] lemma sTgt_none (Y : R.Disk) : Z.sTgt (Y, none) = none := rfl
@[simp] lemma proj_none (Y : R.Disk) : Z.proj (Y, none) = none := rfl

section
variable (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
include T H

omit T H in
lemma period' (Y : R.Disk) {z : ℂ} (hz : z ∈ S (h Y.val.1)) (m : ℤ) :
    Z.Q Y (z + Z.k Y * m) = Z.Q Y z :=
  Z.period Y m z hz

/-- `Q` maps a component into one disk -/
lemma Q_comp {Y Y' : R.Disk} {z w : ℂ} (hz : z ∈ Pre h K P t Y.val.1)
    (hw : w ∈ Cmp h K P t Y.val.1 z) (h1 : Z.Q Y z ∈ Y'.val.2) : Z.Q Y w ∈ Y'.val.2 :=
  by
  have hsub : Cmp h K P t Y.val.1 z ⊆ Pre h K P t Y.val.1 := connectedComponentIn_subset _ _
  have h2t : 2 * t ≤ t₀ := by linarith [H.le_η, H.η_le, H.pos]
  have hWs : ∀ j, Vt K P (2 * t) j ⊆ R.W j := fun j =>
    (Strips.Vt_mono h2t j).trans ((H.thin.sub j).trans inter_subset_left)
  have hVo : ∀ j, IsOpen (Vt K P (2 * t) j) := fun j =>
    (T.cov j).collar.nhd _ (by linarith [H.pos]) (by linarith [H.thin.lt j])
  obtain ⟨j, hj⟩ := hz.2
  have h3 : P Y.val.1 '' Cmp h K P t Y.val.1 z ⊆ Vt K P (2 * t) j :=
    by
    refine
      IsPreconnected.subset_left_of_subset_union (v :=
        ⋃ j' : { j' // j' ≠ j }, Vt K P (2 * t) j') (hVo j) (isOpen_iUnion fun j' => hVo _)
        ?_ ?_ ⟨_, ⟨z, mem_connectedComponentIn hz, rfl⟩, hj⟩
        (isPreconnected_connectedComponentIn.image _
          ((T.cov _).holo.continuousOn.mono fun u hu => (hsub hu).1))
    · refine
        disjoint_iUnion_right.2 fun j' => (R.nbds.disj j j' j'.property.symm).mono (hWs _) (hWs _)
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨j', hj'⟩ := (hsub hu).2
      by_cases h4 : j' = j
      · exact .inl (h4 ▸ hj')
      · exact .inr (mem_iUnion.2 ⟨⟨j', h4⟩, hj'⟩)
  have h4 : Y'.val.1 = j := by
    by_contra hne
    have h5 := disk_over Y' h1
    rw [Z.g_Q Y z hz.1] at h5
    exact disjoint_left.1 (R.nbds.disj _ _ hne) h5 (hWs j hj)
  rw [disk_comp Y' h1, h4]
  refine
    (isPreconnected_connectedComponentIn.image (Z.Q Y)
          ((Z.cont Y).mono fun u hu => (hsub hu).1)).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩ ?_ ⟨w, hw, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_preimage, Z.g_Q Y u (hsub hu).1]; exact hWs j (h3 ⟨u, hu, rfl⟩)

/-- **The final disk of a class**, for all classes. -/
lemma sTgt_orb {Y Y' : R.Disk} {z : ℂ} (hz : z ∈ Pre h K P t Y.val.1)
    (h1 : Z.Q Y z ∈ Y'.val.2) :
    Z.sTgt (Y, some (orb (Z.k Y) (Cmp h K P t Y.val.1 z))) = some Y' :=
  by
  classical
  have h2 : ∃ w ∈ orb (Z.k Y) (Cmp h K P t Y.val.1 z), w ∈ Pre h K P t Y.val.1 :=
    ⟨z, ⟨0, by simpa using mem_connectedComponentIn hz⟩, hz⟩
  change
    (if h : ∃ w ∈ orb (Z.k Y) (Cmp h K P t Y.val.1 z), w ∈ Pre h K P t Y.val.1 then
        diskAt R (Z.Q Y h.choose)
      else none) =
      _
  rw [dite_eq_left h2]
  obtain ⟨⟨m, h3⟩, h4⟩ := h2.choose_spec
  refine diskAt_eq ?_
  rw [← Z.period' Y h4.1 m]; exact Z.Q_comp T H hz h3 h1

omit T in
/-- every point over the thin disks is in a disk -/
lemma exists_disk {Y : R.Disk} {z : ℂ} {j : ZMod p} (hz : z ∈ S (h Y.val.1))
    (hj : P Y.val.1 z ∈ Vt K P (2 * t) j) : ∃ Y' : R.Disk, Y'.val.1 = j ∧ Z.Q Y z ∈ Y'.val.2 :=
  by
  have h2 : F^[n] (Z.Q Y z) ∈ R.W j := by
    rw [Z.g_Q Y z hz]; exact ((H.thin.sub j) (Strips.Vt_mono (by linarith [H.le_η, H.η_le, H.pos])
        j hj)).1
  exact ⟨R.disk j _ h2, rfl, mem_connectedComponentIn (F := F^[n] ⁻¹' R.W j) h2⟩

omit T H in
lemma proj_spec {s : R.Disk × Option (Set ℂ)} {α : Fin D.m × Bool}
    (h1 : Z.proj s = some α) :
    D.src α = s.1.val.1 ∧
      ∃ m : ℤ, s.2 = some (orb (Z.k s.1) ((fun z : ℂ => z + m) '' CC E t α)) :=
  by
  classical
  obtain ⟨Y, _ | O⟩ := s
  · exact absurd h1 (by simp)
  have h2 :
    (if h :
          ∃ α,
            D.src α = Y.val.1 ∧
              ∃ m : ℤ, O = orb (Z.k Y) ((fun z : ℂ => z + m) '' CC E t α) then
        some h.choose
      else none) =
      some α :=
    h1
  by_cases h3 :
    ∃ α, D.src α = Y.val.1 ∧ ∃ m : ℤ, O = orb (Z.k Y) ((fun z : ℂ => z + m) '' CC E t α)
  · rw [dite_eq_left h3] at h2
    obtain rfl := Option.some.inj h2
    obtain ⟨h4, m, h5⟩ := h3.choose_spec
    exact ⟨h4, m, congrArg some h5⟩
  · rw [dite_eq_right h3] at h2; exact absurd h2 (by simp)

/-- translates of `CC α` are components -/
lemma Cmp_CC_add {α : Fin D.m × Bool} {i : ZMod p} (hs : D.src α = i) {z : ℂ} {m : ℤ}
    (hz : z - m ∈ CC E t α) : Cmp h K P t i z = (fun z : ℂ => z + m) '' CC E t α :=
  by
  subst hs
  have h1 := CC_sub_Pre H E hz
  have h2 : z ∈ Pre h K P t (D.src α) := by simpa using Pre_add T h1 m
  ext w; constructor
  · intro hw
    refine ⟨w - m, ?_, by simp⟩
    have h3 := Cmp_add_sub T h2 (-m) hw
    rw [← Cmp_CC T H E hz]; simpa [sub_eq_add_neg] using h3
  · rintro ⟨u, hu, rfl⟩
    rw [← Cmp_CC T H E hz] at hu
    simpa using Cmp_add_sub T h1 m hu

/-- A component that is a translate of `CC α` projects to `α`. -/
lemma proj_eq {Y : R.Disk} {α : Fin D.m × Bool} (hs : D.src α = Y.val.1) {z : ℂ} {m : ℤ}
    (hz : z - m ∈ CC E t α) :
    Z.proj (Y, some (orb (Z.k Y) (Cmp h K P t Y.val.1 z))) = some α :=
  by
  classical
  rw [Cmp_CC_add T H (E := E) hs hz]
  have h3 :
    ∃ β,
      D.src β = Y.val.1 ∧
        ∃ m' : ℤ,
          orb (Z.k Y) ((fun z => z + (m : ℂ)) '' CC E t α) =
            orb (Z.k Y) ((fun z => z + (m' : ℂ)) '' CC E t β) :=
    ⟨α, hs, m, rfl⟩
  change
    (if h :
          ∃ β,
            D.src β = Y.val.1 ∧
              ∃ m' : ℤ,
                orb (Z.k Y) ((fun z => z + (m : ℂ)) '' CC E t α) =
                  orb (Z.k Y) ((fun z => z + (m' : ℂ)) '' CC E t β) then
        some h.choose
      else none) =
      _
  rw [dite_eq_left h3]
  obtain ⟨h4, m', h5⟩ := h3.choose_spec
  refine congrArg some (Eq.symm ?_)
  have h6 : z ∈ orb (Z.k Y) ((fun z => z + (m : ℂ)) '' CC E t α) :=
    ⟨0, z - m, hz, by push_cast; ring⟩
  rw [h5] at h6
  obtain ⟨l, u, hu, h7⟩ := h6
  refine arc_unique T H E (hs.trans h4.symm) hz (m := m + Z.k Y * l - m') ?_
  have h8 : z - m + ((m + Z.k Y * l - m' : ℤ) : ℂ) = u :=
    by
    have : u = z + Z.k Y * l - m' := by rw [← h7]; ring
    rw [this]; push_cast; ring
  rw [h8]; exact hu

omit T H in
/-- the point of a class with projection `α` -/
lemma proj_point {Y : R.Disk} {z : ℂ} (hz : z ∈ Pre h K P t Y.val.1) {α : Fin D.m × Bool}
    (h1 : Z.proj (Y, some (orb (Z.k Y) (Cmp h K P t Y.val.1 z))) = some α) :
    D.src α = Y.val.1 ∧ ∃ m : ℤ, z - m ∈ CC E t α :=
  by
  obtain ⟨h2, m, h3⟩ := Z.proj_spec h1
  refine ⟨h2, ?_⟩
  have h4 : z ∈ orb (Z.k Y) (Cmp h K P t Y.val.1 z) :=
    ⟨0, by simpa using mem_connectedComponentIn hz⟩
  rw [Option.some.inj h3] at h4
  obtain ⟨l, u, hu, h5⟩ := h4
  refine ⟨m - Z.k Y * l, ?_⟩
  have : z - ((m - Z.k Y * l : ℤ) : ℂ) = u :=
    by
    have : u = z + Z.k Y * l - m := by rw [← h5]; ring
    rw [this]; push_cast; ring
  rw [this]; exact hu

omit T H in
lemma proj_src {s : R.Disk × Option (Set ℂ)} {α : Fin D.m × Bool} (h1 : Z.proj s = some α) :
    D.src α = s.1.val.1 :=
  (Z.proj_spec h1).1

lemma proj_tgt {s : R.Disk × Option (Set ℂ)} {α : Fin D.m × Bool} (h1 : Z.proj s = some α) :
    ∃ Y, Z.sTgt s = some Y ∧ Y.val.1 = D.tgt α :=
  by
  obtain ⟨h2, m, h3⟩ := Z.proj_spec h1
  obtain ⟨Y, o⟩ := s
  simp only at h2 h3
  subst h3
  have h4 : ((t : ℂ) * I) ∈ S (2 * t) := by have := H.pos; exact ⟨by simpa using this,
      by simp; linarith⟩
  have h5 := S2 H (D.tgt α) h4
  have h6 : E.M α (t * I) + m - m ∈ CC E t α := by simpa using ⟨_, h4, rfl⟩
  have h7 : E.M α (t * I) + m ∈ S (h Y.val.1) := h2 ▸ add_S (E.M_mem α h5) m
  have h8 : P Y.val.1 (E.M α (t * I) + m) ∈ Vt K P (2 * t) (D.tgt α) := by
    rw [T.P_int _ (h2 ▸ E.M_mem α h5), ← h2, E.P_M α h5]; exact .inr ⟨_, h4, rfl⟩
  obtain ⟨Y', h9, h10⟩ := Z.exists_disk H h7 h8
  exact
    ⟨Y', by rw [← Cmp_CC_add T H (E := E) h2 h6]; exact Z.sTgt_orb T H ⟨h7, _, h8⟩ h10, h9⟩

omit T H in
lemma orb_mod (k : ℕ) (hk : 0 < k) (C : Set ℂ) (m : ℤ) :
    ∃ r < k,
      orb k ((fun z => z + (m : ℂ)) '' C) = orb k ((fun z => z + ((r : ℕ) : ℂ)) '' C) :=
  by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have h1 : (((m % k).toNat : ℕ) : ℤ) = m % k :=
    Int.toNat_of_nonneg (Int.emod_nonneg m hk'.ne')
  refine ⟨(m % k).toNat, by have := Int.emod_lt_of_pos m hk'; omega, ?_⟩
  have h2 : (m : ℂ) = (((m % k).toNat : ℕ) : ℂ) + k * ((m / k : ℤ) : ℂ) :=
    by
    have h3 : (m : ℂ) = ((m % k + k * (m / k) : ℤ) : ℂ) := by rw [Int.emod_add_mul_ediv]
    rw [h3, ← h1]; push_cast; rfl
  ext z; constructor
  · rintro ⟨l, u, hu, h3⟩
    refine ⟨l - m / k, u, hu, ?_⟩
    simp only at h3 ⊢
    rw [h2] at h3; push_cast; linear_combination h3
  · rintro ⟨l, u, hu, h3⟩
    refine ⟨l + m / k, u, hu, ?_⟩
    simp only at h3 ⊢
    rw [h2]; push_cast; linear_combination h3

omit T H in
/-- **Lemma 3.4(a)**: an oriented arc has at most `deg` lifts that start at a given disk. -/
theorem lift_card (Y : R.Disk) (α : Fin D.m × Bool) :
    {s : R.Disk × Option (Set ℂ) | s.1 = Y ∧ Z.proj s = some α}.encard ≤
      R.tow.deg n (R.comp Y) :=
  by
  have h1 :
    {s : R.Disk × Option (Set ℂ) | s.1 = Y ∧ Z.proj s = some α} ⊆
      (fun r : ℕ =>
          ((Y, some (orb (Z.k Y) ((fun z => z + (r : ℂ)) '' CC E t α))) :
            R.Disk × Option (Set ℂ))) ''
        (Finset.range (Z.k Y) : Set ℕ) :=
    by
    rintro ⟨Y', o⟩ ⟨rfl, h2⟩
    obtain ⟨-, m, h3⟩ := Z.proj_spec h2
    obtain ⟨r, hr, h4⟩ := orb_mod (Z.k Y') (Z.k_pos Y') (CC E t α) m
    exact ⟨r, by simpa using hr, by simp only at h3 ⊢; rw [h3, h4]⟩
  refine (encard_le_encard h1).trans ((encard_image_le _ _).trans ?_)
  rw [encard_coe_eq_coe_finsetCard, Finset.card_range]
  exact_mod_cast Z.k_le Y

/-! ### The classes of the segments -/

variable {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i : ℕ} (hi : i < Z.N ℓ)
include hℓ hi

omit T in
lemma end_Pre (h1 : (Z.tgt ℓ i).isSome) : Z.lift ℓ i (Z.d ℓ i) ∈ Pre h K P t (Z.src ℓ i).val.1 := by
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 h1
  have h2 := Z.tgt_mem ℓ hℓ i hi Y hY
  have h3 := Z.lift_on ℓ hℓ i hi
  have h4 := h3.mem _ (Z.J_end ℓ hℓ i hi h1)
  refine ⟨h4, Y.val.1, ?_⟩
  rw [← Z.g_Q _ _ h4, h3.eq _ (Z.J_end ℓ hℓ i hi h1)]
  exact Strips.Vc_sub_Vt (by linarith [H.pos]) _ h2.2

lemma sTgt_cls : Z.sTgt (Z.cls ℓ i) = Z.tgt ℓ i :=
  by
  rcases h1 : Z.tgt ℓ i with _ | Y
  · rw [cls, h1]; rfl
  · have h2 : (Z.tgt ℓ i).isSome := by rw [h1]; rfl
    have h3 := Z.lift_on ℓ hℓ i hi
    have h4 :
      Z.cls ℓ i =
        (Z.src ℓ i,
          some
            (orb (Z.k (Z.src ℓ i)) (Cmp h K P t (Z.src ℓ i).val.1 (Z.lift ℓ i (Z.d ℓ i))))) :=
      by rw [cls, h1]; rfl
    rw [h4]
    refine Z.sTgt_orb T H (Z.end_Pre H hℓ hi h2) ?_
    rw [h3.eq _ (Z.J_end ℓ hℓ i hi h2)]; exact (Z.tgt_mem ℓ hℓ i hi Y h1).1

omit hi in
omit T H in
lemma src_zero : Z.src ℓ 0 = R.prim hn (D.hs ℓ.1) := by
  have h1 := (Z.src_mem ℓ hℓ 0 (Z.N_pos ℓ hℓ)).1
  rw [Z.c_zero ℓ hℓ] at h1
  exact disk_unique h1 (Z.trim ℓ hℓ).start.1

omit T H in
lemma src_ne (h1 : 1 ≤ i) (j : ZMod p) : Z.src ℓ i ≠ R.prim hn j := fun h2 => by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have h3 := Z.src_mem ℓ hℓ _ hi
  rw [h2] at h3
  have h4 := Z.d_le_c ℓ hℓ i hi
  have h5 := Z.c_lt_d ℓ hℓ i (by omega)
  have h6 := Z.le_c ℓ hℓ i (by omega)
  have h7 := Z.c_lt_d ℓ hℓ _ hi
  have h8 := Z.d_le ℓ hℓ _ hi
  exact (Z.trim ℓ hℓ).avoid _ ⟨by linarith, by linarith⟩ j h3.1 h3.2

omit hi in
omit T H in
lemma tgt_last {Y : R.Disk} (h1 : Z.tgt ℓ (Z.N ℓ - 1) = some Y) : ∃ j, Y = R.prim hn j :=
  by
  have h0 := Z.N_pos ℓ hℓ
  have h2 : Z.N ℓ - 1 + 1 = Z.N ℓ := by omega
  rcases (Z.trim ℓ hℓ).stop with h3 | ⟨j, h3, h4, -⟩
  · rw [Z.tgt_esc ℓ hℓ _ h2 h3] at h1; exact absurd h1 (by simp)
  · have h5 :=
      Z.pass_last ℓ hℓ _ h2 (Z.b ℓ) ⟨Z.d_le ℓ hℓ _ (by omega), le_rfl⟩ (R.prim hn j)
        ⟨h3, h4⟩
    exact ⟨j, Option.some.inj (h1.symm.trans h5)⟩

end
end SegData

end MLC.Surf
