/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtV
public import LeanPool.MandelbrotLocalConnectivity.CsK

/-!
# The projection of the classes, and the system of paths of the escaping leaves

After section 27 of `MLC/SurfaceCoverP.lean`, for `EscData`. Section 26 there (`Mid.sdown`,
`Mid.lift_card`) is general and is used as it is.
* `tgt_sdown`, `lift_card_up`: the fields `uTgt_down`, `lift_card_up` of `Ct.Cover`.
  **`useg_down`**: the class of a segment upstairs projects to `EscData.cls`, also for the last
  segment.
* **`hit_seg`**: up to a hit all segments have a target, so `hit < N`: the last segment is in no
  prefix.
* **`sys`**, **`pas`**: the lifted leaves are a system of disjoint embedded paths through the
  islands, with the passages between their segments.
-/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped Finset

noncomputable section
namespace MLC.Ct
open Funnel (S isOpen_S S_mono)
open MLC.Surf MLC.Tw MLC.SCov
open Walks (vis met hit hit_new hit_le hit_pos)
open MLC.Surf.SegData (Pre)

section Segs
variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : FrameS F x₀ K n} (o : R.Sheet) {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U (K 0) lw Ce} {φ : ℂ → ℂ} {V : Set ℂ}
  {Γ : Lifts D φ V (K n)} {hn : (n : ZMod p) = 0} {t₀ η t : ℝ} (T : StripsS R U h P)
  (H : FineS R U h P t₀ η t) (hRU : ∀ i, R.W i ⊆ U)

section Covers
variable (C : CoversS R h P t₀)
local notation "𝐘" => geo o T H hRU
local notation "𝐍" => mid o T H hRU C

/-- `uTgt_down` -/
theorem tgt_sdown (s : USeg 𝐘.arch) : (s.tgt).map (R.down o) = C.sTgt t (𝐍.sdown s) := by
  rcases s.cases with ⟨a, rfl⟩ | ⟨I, rfl⟩
  · obtain ⟨I, hI⟩ := a.property.2.1; obtain ⟨J, hJ⟩ := a.property.2.2
    obtain ⟨O, hO⟩ := 𝐍.Dn_all hI
    rw [𝐍.sdown_cl hI hO, tgt_cl hJ]
    obtain ⟨ψ, c1, c2, c3, c4, c5, rfl⟩ := hO
    refine (C.sTgt_orb T H (Y := R.down o I) (Y' := R.down o J) (z := ψ 1) c5 ?_).symm
    have h1 : C.Q (R.down o I) (ψ 1) = R.vp o (a.val 1) := c4 1
    rw [h1]; exact 𝐍.vp_ile J _ hJ.1
  · rfl

/-- `lift_card_up` -/
theorem lift_card_up (E : D.Quads h P) (I : R.Isl o) (α : Fin D.m × Bool) :
    {s : USeg 𝐘.arch | s.src = I ∧ C.proj E t (𝐍.sdown s) = some α}.encard ≤
      Nat.card (R.H I.val.1) :=
  by
  by_cases hα : D.src α = I.val.1
  swap
  · have : {s : USeg 𝐘.arch | s.src = I ∧ C.proj E t (𝐍.sdown s) = some α} = ∅ :=
      by
      refine eq_empty_of_forall_notMem fun s hs => hα ?_
      rw [C.proj_src hs.2, 𝐍.sdown_fst, hs.1]; rfl
    rw [this]; simp
  refine 𝐍.lift_card I _ (C := CC E t α) ?_ ?_ ?_
  · change CC E t α ⊆ Pre h (K 0) P t I.val.1; rw [← hα]; exact CC_sub_Pre H E
  · intro w hw; change Cmp h (K 0) P t I.val.1 w = _; rw [← hα]; exact Cmp_CC T H E hw
  · rintro s ⟨h1, h2⟩
    rcases s.cases with ⟨a, rfl⟩ | ⟨J, rfl⟩
    · obtain ⟨I', hI⟩ := a.property.2.1
      obtain rfl : I' = I := (src_cl hI).symm.trans h1
      obtain ⟨O, hO⟩ := 𝐍.Dn_all hI
      rw [𝐍.sdown_cl hI hO] at h2
      obtain ⟨ψ, c1, c2, c3, c4, c5, rfl⟩ := hO
      exact
        ⟨a, rfl, hI, ψ, c1, c2, c3, c4,
          (C.proj_point (Y := R.down o I') (z := ψ 1) c5 h2).2⟩
    · cases h2
end Covers

variable {o} (hV : V = ft F 0 n ⁻¹' U) {Z : EscData R hn h P Γ t₀ η t}
  {pos : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o}
  (hpos : ∀ ℓ, LiftsS o Z ℓ fun i y => pos (i, ℓ, y)) (ℓ : Z.L × Fin (R.mdeg o))

local notation "𝐘" => geo o T H hRU
local notation "𝐍" => mid o T H hRU Z.toCoversS

/-- `useg_down` -/
theorem useg_down {i : ℕ} (hi : i < Z.N ℓ.1) :
    𝐍.sdown (useg T H hRU hV hpos ℓ i) = Z.cls ℓ.1 i :=
  by
  obtain ⟨I, h1, h2⟩ := exists_src T H hRU hpos ℓ hi
  by_cases h3 : i + 1 < Z.N ℓ.1
  · have hcd := (Z.c_lt_d _ ℓ.1.property i hi).le
    have h5 := cd_J ℓ h3
    have h6 := Z.lift_on _ ℓ.1.property i hi
    rw [useg_some T H hRU hV hpos ℓ h3,
      𝐍.sdown_cl (I := I) (O :=
        orbk (Z.k (R.down o I))
          (connectedComponentIn (𝐘.Pr I.val.1) (Z.lift ℓ.1 i (Z.d ℓ.1 i))))
        (by simpa [sp] using h2) ?_]
    · change (R.down o I, _) = _
      have h7 : I.val.1 = (Z.src ℓ.1 i).val.1 := congrArg (fun W : R.Disk => W.val.1) h1
      rw [EscData.cls, ite_eq_left h3, h1, h7]; rfl
    · refine
        ⟨cut (Z.lift ℓ.1 i) (Z.c ℓ.1 i) (Z.d ℓ.1 i), cut_cont hcd (h6.cont.mono h5),
          fun y => ?_, by rw [cut_zero]; exact Z.lift_start _ ℓ.1.property i hi, fun y => ?_, ?_,
          by rw [cut_one]; rfl⟩
      · have := h6.mem _ (h5 (cut_mem hcd y)); rw [← h1] at this; exact this
      · have := h6.eq _ (h5 (cut_mem hcd y)); rw [← h1] at this
        refine this.trans (gmS_vp hpos ℓ (cd_sub ℓ h3 (cut_mem hcd y))).symm
      · have := Z.end_Pre H ℓ.1.property h3
        rw [← h1] at this
        rw [cut_one]; exact this
  · rw [useg_none T H hRU hV hpos ℓ h3, isAt_eq T H hRU ℓ h2]
    change (R.down o I, none) = _
    rw [EscData.cls, ite_eq_right h3, h1]

/-- the vertices of a lifted leaf -/
def vv : ℕ → Option (R.Isl o) := vis USeg.src USeg.tgt (useg T H hRU hV hpos ℓ)

lemma vv_eq {i : ℕ} (hi : i < Z.N ℓ.1) :
    vv T H hRU hV hpos ℓ i = some (useg T H hRU hV hpos ℓ i).src := by
  cases i with
  | zero => rfl
  | succ i => exact uchain T H hRU hV hpos ℓ hi

/-- **Up to a hit all segments have a target**, so the last segment is not among them. -/
lemma hit_seg {j : ℕ} (hj : 1 ≤ j)
    (hh : ∃ k ≤ Z.N ℓ.1, j + 1 ≤ #(met (vv T H hRU hV hpos ℓ) k)) :
    0 < hit (vv T H hRU hV hpos ℓ) j ∧
      hit (vv T H hRU hV hpos ℓ) j < Z.N ℓ.1 ∧
        ∀ i < hit (vv T H hRU hV hpos ℓ) j, i + 1 < Z.N ℓ.1 :=
  by
  obtain ⟨k, hk, h1⟩ := hh
  have h2 := (hit_le h1).trans hk
  have h0 := hit_pos hj ⟨k, h1⟩
  have h3 : hit (vv T H hRU hV hpos ℓ) j < Z.N ℓ.1 :=
    by
    refine lt_of_le_of_ne h2 fun h3 => ?_
    obtain ⟨x, h5, -⟩ := hit_new hj ⟨k, h1⟩
    obtain ⟨i, hi⟩ : ∃ i, hit (vv T H hRU hV hpos ℓ) j = i + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    rw [hi] at h5 h3
    have h6 : vv T H hRU hV hpos ℓ (i + 1) = none :=
      useg_tgt_none T H hRU hV hpos ℓ (by omega)
    rw [h6] at h5; cases h5
  exact ⟨h0, h3, fun i hi => by omega⟩

/-- up to a hit the path is below its end -/
lemma hit_U {j : ℕ} (hj : 1 ≤ j)
    (hh : ∃ k ≤ Z.N ℓ.1, j + 1 ≤ #(met (vv T H hRU hV hpos ℓ) k)) :
    Icc (Z.c ℓ.1 0) (Z.d ℓ.1 (hit (vv T H hRU hV hpos ℓ) j - 1)) ⊆
      Ico (Z.a ℓ.1) (Γ.s ℓ.1) :=
  fun _ hy => by
  obtain ⟨h1, h2, h3⟩ := hit_seg T H hRU hV hpos ℓ hj hh
  exact
    ⟨(Z.c_zero _ ℓ.1.property).ge.trans hy.1,
      hy.2.trans_lt (d_mem' ℓ (h3 _ (Nat.sub_lt h1 one_pos))).2⟩

/-- **The lifted leaves form a system of disjoint embedded paths through the islands.** -/
def sys : Sys 𝐘.arch (Z.L × Fin (R.mdeg o))
    where
  v := vv T H hRU hV hpos
  len ℓ := Z.N ℓ.1
  γ := gmS o Z pos
  c ℓ := Z.c ℓ.1
  d ℓ := Z.d ℓ.1
  dom ℓ := Ico (Z.a ℓ.1) (Γ.s ℓ.1)
  inj := by
    rintro ⟨ℓ, y⟩ h1 ⟨ℓ', y'⟩ h2 e
    obtain ⟨rfl, rfl⟩ := gmS_inj hpos h1 h2 e; rfl
  sub ℓ j hj hh := hit_U T H hRU hV hpos ℓ hj hh
  wk ℓ j hj
    hh := by
    obtain ⟨h1, h2, h3⟩ := hit_seg T H hRU hV hpos ℓ hj hh
    have hs := hit_U T H hRU hV hpos ℓ hj hh
    refine
      ⟨h1, fun i hi => Z.c_lt_d _ ℓ.1.property i (by omega), fun i hi =>
        Z.d_le_c _ ℓ.1.property i (by omega), fun i hi => ?_, fun i hi => ?_, fun i hi y hy J hJ =>
        ?_, fun i hi y hy J hJ => ?_, (gmS_cont hpos ℓ).mono hs, fun y hy =>
        gm_U T H hRU hV hpos ℓ (hs hy), fun y hy J hJ h0 => ?_⟩
    · obtain ⟨I, -, hI⟩ := exists_src T H hRU hpos ℓ (i := i) (by omega)
      exact
        ⟨I, by rw [vv_eq T H hRU hV hpos ℓ (by omega), useg_src T H hRU hV hpos ℓ hI], hI⟩
    · obtain ⟨I, -, hI⟩ := exists_tgt T H hRU hpos ℓ (h3 i hi)
      exact ⟨I, useg_tgt T H hRU hV hpos ℓ (h3 i hi) hI, hI⟩
    · exact seg_free T H hRU hpos ℓ (by omega) hy (𝐘.mem_VV.2 ⟨J, hJ⟩)
    · have h4 := h3 i (by omega)
      obtain ⟨I, -, hI⟩ := exists_tgt T H hRU hpos ℓ h4
      rw [(pass_up T H hRU hV hpos ℓ h4 hI).1 y hy J hJ]
      exact useg_tgt T H hRU hV hpos ℓ h4 hI
    · have hN := Z.N_pos _ ℓ.1.property
      obtain ⟨I, hI', hI⟩ := exists_src T H hRU hpos ℓ hN
      have h4 : vv T H hRU hV hpos ℓ 0 = some I := by
        rw [vv_eq T H hRU hV hpos ℓ hN, useg_src T H hRU hV hpos ℓ hI]
      obtain rfl : I = J := Option.some.inj (h4.symm.trans h0)
      have h5 := disk_of T H hRU hpos ℓ (hs (Ioo_subset_Icc_self hy)) hJ
      rw [hI', Z.src_zero _ ℓ.1.property] at h5
      exact
        Z.avoid _ ℓ.1.property y ⟨(Z.c_zero _ ℓ.1.property) ▸ hy.1,
            (hs (Ioo_subset_Icc_self hy)).2⟩ _ h5

/-- **The passages of the lifted leaves** -/
def pas : Pas (sys T H hRU hV hpos) (USeg 𝐘.arch)
    where
  cls := useg T H hRU hV hpos
  cls_eq ℓ ℓ' j j' hj hj' hh hh' i i' hi hi'
    e := by
    obtain ⟨h1, h2, h3⟩ := hit_seg T H hRU hV hpos ℓ hj hh
    obtain ⟨h1', h2', h3'⟩ := hit_seg T H hRU hV hpos ℓ' hj' hh'
    rw [useg_some T H hRU hV hpos ℓ (h3 i hi), useg_some T H hRU hV hpos ℓ' (h3' i' hi'),
      cl_eq] at e
    exact e
  Q := 𝐘.ile
  isle_Q I := inter_subset_left
  Q_disj := 𝐘.ile_disj
  Q_S I T' hI := 𝐘.ile_S hI
  gap ℓ j hj hh i
    hi := by
    obtain ⟨h1, h2, h3⟩ := hit_seg T H hRU hV hpos ℓ hj hh
    have h4 := h3 i ((Nat.lt_succ_self i).trans hi)
    obtain ⟨I, -, hI⟩ := exists_tgt T H hRU hpos ℓ h4
    exact ⟨I, useg_tgt T H hRU hV hpos ℓ h4 hI, (pass_up T H hRU hV hpos ℓ h4 hI).2⟩

end Segs
end MLC.Ct
