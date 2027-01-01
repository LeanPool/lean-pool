/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PullA
public import LeanPool.MandelbrotLocalConnectivity.SiblingRayF

/-! # Filling a plane domain

Second part of the proof of `LitRen.Mil00bS.pull`; see notes-review/Pull-proof.md, 2 and 4.

`D` is a bounded open connected set (the thickened sector, `y ∈ D`), `N` the component of the
complement of `D` that contains a neighbourhood of infinity, `Fil D N y` the component of `y` in
the complement of `N`.
* `Fill.simply`: `Fil` is simply connected;
* `Fill.stay`: if `g : W → Fil` is a pulled back disk, `T` is connected, `z ∈ T ∩ W` and `T` does
  not meet `W ∩ g⁻¹(D)`, then `T ⊆ W`;
* `Fill.closure_sub`: `closure W ⊆ Fil`, if `W ∩ g⁻¹(D)` lies in a closed subset of `D`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC

/-- the filled domain -/
def Fil (N : Set ℂ) (y : ℂ) : Set ℂ := connectedComponentIn Nᶜ y

/-- `D` and the unbounded component `N` of its complement -/
structure Fill (D N : Set ℂ) (y : ℂ) (ρ : ℝ) : Prop where
  isOpen : IsOpen D
  conn : IsPreconnected D
  mem : y ∈ D
  comp : ∃ p ∈ Dᶜ, N = connectedComponentIn Dᶜ p
  inf : ∀ z : ℂ, ρ ≤ ‖z‖ → z ∈ N

namespace Fill
variable {D N : Set ℂ} {y : ℂ} {ρ : ℝ} (h : Fill D N y ρ)
include h

lemma sub : N ⊆ Dᶜ := by obtain ⟨p, -, rfl⟩ := h.comp; exact connectedComponentIn_subset _ _

lemma closedN : IsClosed N := by
  obtain ⟨p, hp, rfl⟩ := h.comp
  refine isClosed_of_closure_subset fun z hz => ?_
  have h1 : IsPreconnected (insert z (connectedComponentIn Dᶜ p)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hz subset_closure)
  have h2 : z ∈ Dᶜ :=
    closure_minimal (connectedComponentIn_subset _ _) h.isOpen.isClosed_compl hz
  exact
    h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hp))
      (insert_subset h2 (connectedComponentIn_subset _ _)) (mem_insert _ _)

lemma connN : IsPreconnected N := by obtain ⟨p, -, rfl⟩ := h.comp; exact
    isPreconnected_connectedComponentIn

lemma maxN {T : Set ℂ} (hT : IsPreconnected T) (hTD : T ⊆ Dᶜ) (hne : (T ∩ N).Nonempty) : T ⊆ N := by
  obtain ⟨p, -, rfl⟩ := h.comp
  obtain ⟨x, hx, hxN⟩ := hne
  rw [connectedComponentIn_eq hxN]; exact hT.subset_connectedComponentIn hx hTD

lemma unbdd : ¬Bornology.IsBounded N := fun hb =>
  by
  obtain ⟨r, hr⟩ := hb.exists_norm_le
  have h1 :=
    hr ((|ρ| + |r| + 1 : ℝ) : ℂ) (h.inf _ (by
          rw [norm_real, Real.norm_of_nonneg (by positivity)]
          linarith [le_abs_self ρ, abs_nonneg r]))
  rw [norm_real, Real.norm_of_nonneg (by positivity)] at h1
  linarith [le_abs_self r, abs_nonneg ρ]

lemma D_sub : D ⊆ Fil N y := h.conn.subset_connectedComponentIn h.mem fun _ hz hz' => h.sub hz' hz

lemma isOpenF : IsOpen (Fil N y) := h.closedN.isOpen_compl.connectedComponentIn

omit h in
lemma connF : IsPreconnected (Fil N y) := isPreconnected_connectedComponentIn

omit h in
lemma not_N {z : ℂ} (hz : z ∈ Fil N y) : z ∉ N := connectedComponentIn_subset _ _ hz

lemma bdd {z : ℂ} (hz : z ∈ Fil N y) : ‖z‖ < ρ := by by_contra! h1; exact not_N hz (h.inf z h1)

omit h in
/-- the boundary is in `N` -/
lemma bdry {z x : ℂ} (hz : z ∈ closure (connectedComponentIn Nᶜ x))
    (hz' : z ∉ connectedComponentIn Nᶜ x) : z ∈ N :=
  by
  by_contra h1
  by_cases hx : x ∈ Nᶜ
  · have h2 : IsPreconnected (insert z (connectedComponentIn Nᶜ x)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hz subset_closure)
    exact
      hz'
        (h2.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
          (insert_subset h1 (connectedComponentIn_subset _ _)) (mem_insert _ _))
  · rw [connectedComponentIn_eq_empty hx, closure_empty] at hz; exact hz

/-- a point outside is joined to infinity outside -/
lemma esc {x : ℂ} (hx : x ∉ Fil N y) : ∃ S : Set ℂ, x ∈ S ∧ IsPreconnected S ∧ S ⊆ (Fil N y)ᶜ ∧ ¬
    Bornology.IsBounded S := by
  have hN : N ⊆ (Fil N y)ᶜ := fun z hz hz' => not_N hz' hz
  by_cases hxN : x ∈ N
  · exact ⟨N, hxN, h.connN, hN, h.unbdd⟩
  · set V := connectedComponentIn Nᶜ x with hV
    have hxV : x ∈ V := mem_connectedComponentIn hxN
    have hdis : Disjoint V (Fil N y) := by
      rw [disjoint_left]
      intro z hz hz'
      refine hx ?_
      change x ∈ connectedComponentIn Nᶜ y
      rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]; exact hxV
    have hVo : IsOpen V := h.closedN.isOpen_compl.connectedComponentIn
    -- a boundary point
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ closure V, z ∉ V := by
      by_contra! hcon
      have h1 : V = univ := IsClopen.eq_univ (s := V) ⟨isClosed_of_closure_subset hcon, hVo⟩ ⟨x,
          hxV⟩
      obtain ⟨w, hw⟩ : N.Nonempty := by
        by_contra h2; rw [not_nonempty_iff_eq_empty] at h2; exact h.unbdd (h2 ▸
            Bornology.isBounded_empty)
      exact connectedComponentIn_subset _ _ (h1 ▸ mem_univ w : w ∈ V) hw
    refine ⟨closure V ∪ N, Or.inl (subset_closure hxV),
        (isPreconnected_connectedComponentIn.closure).union z hz (bdry hz hz') h.connN,
        union_subset ?_ hN, fun hb => h.unbdd (hb.subset subset_union_right)⟩
    exact fun w hw hw' => disjoint_left.1 (hdis.closure_left h.isOpenF) hw hw'

theorem simply (hRM : Ident.RiemannMapping) : IsSimplyConnected (Fil N y) :=
  SibRay.simply_of hRM h.isOpenF connF (h.D_sub h.mem) (x₀ := (ρ : ℂ))
    (fun h1 => not_N h1 (h.inf _ (by rw [norm_real]; exact Real.le_norm_self ρ)))
    fun _ hx => h.esc hx

/-- a piece of the complement of `D`, open and closed in it, that contains a given point outside
`N` and does not meet `N` -/
lemma piece {u : ℂ} (hu : u ∈ Dᶜ) (huN : u ∉ N) : ∃ H : Set ℂ, u ∈ H ∧ IsClosed H ∧ H ⊆ Dᶜ ∧
    Disjoint H N ∧ ∃ O : Set ℂ, IsOpen O ∧ H = Dᶜ ∩ O := by
  set C : Set ℂ := Dᶜ ∩ closedBall 0 ρ with hC
  have hCc : IsCompact C := (isCompact_closedBall _ _).inter_left h.isOpen.isClosed_compl
  have huC : u ∈ C := ⟨hu, mem_closedBall_zero_iff.2 (by by_contra! h1; exact huN (h.inf u h1.le))⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  -- the component of `u` in `C`
  have h1 : Disjoint (connectedComponent (⟨u, huC⟩ : C)) (Subtype.val ⁻¹' N) := by
    rw [disjoint_left]
    intro z hz hzN
    refine huN (h.maxN (T := Subtype.val '' connectedComponent (⟨u, huC⟩ : C))
        (isPreconnected_connectedComponent.image _ continuous_subtypeVal.continuousOn) ?_ ⟨z, ⟨z,
        hz, rfl⟩, hzN⟩ ⟨_, mem_connectedComponent, rfl⟩)
    rintro _ ⟨w, -, rfl⟩; exact w.property.1
  rw [connectedComponent_eq_iInter_isClopen] at h1
  have h2 : IsCompact (Subtype.val ⁻¹' N : Set C) := (h.closedN.preimage
      continuous_subtypeVal).isCompact
  obtain ⟨F, hFc, hFu, hF⟩ : ∃ F : Set C, IsClopen F ∧ (⟨u, huC⟩ : C) ∈ F ∧ ∀ z ∈ F, (z : ℂ)
      ∉ N := by
    obtain ⟨T, hT⟩ := h2.elim_finite_subfamily_closed (fun s : { s : Set C // IsClopen s ∧ (⟨u,
        huC⟩ : C) ∈ s } => (s : Set C)) (fun s => s.property.1.isClosed) h1.symm
    exact ⟨⋂ s ∈ T, (s : Set C), isClopen_biInter_finset fun s _ => s.property.1,
        mem_iInter₂.2 fun s _
        => s.property.2, fun z hz hzN => disjoint_left.1 hT hzN hz⟩
  obtain ⟨O, hO, hOF⟩ := isOpen_induced_iff.1 hFc.2
  have hdis : Disjoint (Subtype.val '' F) N := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzN
    exact hF z hz hzN
  refine ⟨Subtype.val '' F, ⟨_, hFu, rfl⟩, (hFc.1.isCompact.image
      continuous_subtypeVal).isClosed, ?_, hdis, O ∩ ball 0 ρ, hO.inter isOpen_ball, ?_⟩
  · rintro _ ⟨z, -, rfl⟩; exact z.property.1
  · ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      have h3 : w ∈ Subtype.val ⁻¹' O := hOF ▸ hw
      refine ⟨w.property.1, h3, mem_ball_zero_iff.2 ?_⟩
      by_contra! h4
      exact disjoint_left.1 hdis ⟨w, hw, rfl⟩ (h.inf _ h4)
    · rintro ⟨h3, h4, h5⟩
      refine ⟨⟨z, h3, ball_subset_closedBall h5⟩, ?_, rfl⟩
      rw [← hOF]; exact h4

variable {g φ ψ : ℂ → ℂ} {W : Set ℂ}

/-- **The filled part does not reach the boundary.** -/
theorem stay (m : Mod g W (Fil N y) φ ψ) (hg : Continuous g) {T : Set ℂ}
    (hT : IsPreconnected T) (hTD : ∀ z ∈ T, z ∈ W → g z ∉ D) {z : ℂ} (hz : z ∈ T)
    (hzW : z ∈ W) : T ⊆ W := by
  have hzU := m.maps hzW
  obtain ⟨H, h1, h2, h3, h4, O', hO', hHO⟩ :=
    h.piece (hTD z hz hzW)
      (not_N hzU)
  -- Choose an open neighborhood of `H` whose closure avoids the rest of `Dᶜ`.
  obtain ⟨O, hO, hHs, hOc⟩ :=
    normal_exists_closure_subset h2
      (h.isOpen.isClosed_compl.inter hO'.isClosed_compl).isOpen_compl
      (fun w hw hw' => hw'.2 (hHO ▸ hw : w ∈ Dᶜ ∩ O').2)
  have hOH : ∀ w ∈ closure O, w ∉ D → w ∈ H := fun w hw hwD =>
    by
    rw [hHO]; refine ⟨hwD, ?_⟩
    by_contra h5; exact hOc hw ⟨hwD, h5⟩
  have hsub : T ⊆ W ∩ g ⁻¹' O :=
    by
    refine
      hT.subset_of_closure_inter_subset (m.isOpen.inter (hO.preimage hg))
        ⟨z, hz, hzW, hHs h1⟩ ?_
    rintro w ⟨hw, hwT⟩
    have h5 : w ∈ closure W := closure_mono inter_subset_left hw
    have h6 : g w ∈ closure O := map_mem_closure hg hw fun x hx => hx.2
    by_cases hwW : w ∈ W
    · exact ⟨hwW, hHs (hOH _ h6 (hTD w hwT hwW))⟩
    · exfalso
      have h7 : g w ∉ Fil N y := fun h8 => hwW (m.closed hg h5 h8)
      have h8 : g w ∈ N := bdry (map_mem_closure hg h5 fun x hx => m.maps hx) h7
      exact disjoint_left.1 h4 (hOH _ h6 (h.sub h8)) h8
  exact fun w hw => (hsub hw).1

/-- **Compact inclusion.** -/
theorem closure_sub (m : Mod g W (Fil N y) φ ψ) (hg : Continuous g)
    (hWb : Bornology.IsBounded W) {C' : Set ℂ} (hC : IsClosed C') (hCD : C' ⊆ D)
    (hsub : ∀ z ∈ W, g z ∈ D → z ∈ C') : closure W ⊆ Fil N y :=
  by
  intro x hx
  by_contra hxU
  obtain ⟨S, s1, s2, s3, s4⟩ := h.esc hxU
  have hSC : S ⊆ C'ᶜ := fun w hw hw' =>
    s3 hw
      (h.D_sub (hCD hw'))
        -- the component of `x` in the complement of `C'` is open, so it meets `W`
  set V := connectedComponentIn C'ᶜ x with hV
  have hVo : IsOpen V := hC.isOpen_compl.connectedComponentIn
  have hSV : S ⊆ V := s2.subset_connectedComponentIn s1 hSC
  obtain ⟨z, hzV, hzW⟩ := mem_closure_iff.1 hx V hVo (hSV s1)
  have h1 :=
    h.stay m hg isPreconnected_connectedComponentIn
      (fun w hw hwW hwD => (connectedComponentIn_subset _ _ hw : w ∈ C'ᶜ) (hsub w hwW hwD))
      hzV hzW
  exact s4 (hWb.subset (hSV.trans h1))

end Fill
end MLC.LitRen
