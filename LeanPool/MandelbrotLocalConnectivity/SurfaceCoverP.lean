/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverO

/-! ## 26. The projection of classes, and the number of lifts of an arc -/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
open Surf
open Walks (vis met hit hit_new hit_le hit_pos)

namespace Mid
variable {ι X Isl : Type} [TopologicalSpace X] [T2Space X] {Y : Geo ι X Isl} {Disk : Type}
  (N : Mid Y Disk)

open scoped Classical in
/-- **`ϖ` on classes** -/
def sdown : USeg Y.arch → Disk × Option (Set ℂ)
  | .inl q =>
    (N.down (USeg.src (.inl q)),
      if h : ∃ O, N.Dn (USeg.src (.inl q)) q.out.val O then some h.choose else none)
  | .inr I => (N.down I, none)

omit [T2Space X] in
lemma Dn_all {I : Isl} {a : Pth Y.arch} (h : a.val 0 ∈ Y.arch.isle I) : ∃ O, N.Dn I a.val O := by
  obtain ⟨a, h1, h2, J, h3⟩ := a
  obtain ⟨O, h4, -⟩ := N.exists_Dn (Hom.refl a.continuous h1 h h3); exact ⟨O, h4⟩

omit [T2Space X] in
lemma sdown_cl {a : Pth Y.arch} {I : Isl} {O : Set ℂ} (h : a.val 0 ∈ Y.arch.isle I)
    (hO : N.Dn I a.val O) : N.sdown (cl a) = (N.down I, some O) :=
  by
  classical
  have h0 : a ≈ (Quotient.mk (Pth.setoid Y.arch) a).out :=
    Quotient.exact (Quotient.out_eq _).symm
  have h1 : Seq Y.arch a.val (Quotient.mk (Pth.setoid Y.arch) a).out.val := h0
  have h2 : USeg.src (.inl (Quotient.mk _ a) : USeg Y.arch) = I := src_cl h
  obtain ⟨I', J', h3⟩ := h1
  obtain rfl : I' = I :=
    by
    obtain ⟨F, k1, k2, k3, k4, k5, k6⟩ := h3.exists_map
    exact Y.arch.disj _ _ _ (k5 0 ▸ k3 0) h
  obtain ⟨O', h4, h5⟩ := N.exists_Dn h3
  obtain rfl := h4.unique N hO
  change (N.down _, _) = _
  rw [h2]
  have h6 : ∃ O, N.Dn I' (Quotient.mk (Pth.setoid Y.arch) a).out.val O := ⟨_, h5⟩
  rw [dite_eq_left h6, h6.choose_spec.unique N h5]

omit [T2Space X] in
lemma sdown_fst (s : USeg Y.arch) : (N.sdown s).1 = N.down s.src := by
  rcases s with q | I <;> rfl

omit [T2Space X] in
/--
**Lemma 3.4(a) upstairs**: at most `dg I` classes at the island `I` end, in the annular cover, in
translates of one component `C`.
-/
theorem lift_card (I : Isl) (A : Set (USeg Y.arch)) {C : Set ℂ}
    (hCP : C ⊆ Y.Pr (Y.own I))
    (hC : ∀ w ∈ C, connectedComponentIn (Y.Pr (Y.own I)) w = C)
    (hA :
      ∀ s ∈ A,
        ∃ a : Pth Y.arch,
          s = cl a ∧
            a.val 0 ∈ Y.arch.isle I ∧
              ∃ ψ : unitInterval → ℂ,
                Continuous ψ ∧
                  (∀ y, ψ y ∈ S (Y.h (Y.own I))) ∧
                    (ψ 0).im = Y.t ∧
                      (∀ y, N.Q (N.down I) (ψ y) = N.vp (a.val y)) ∧
                        ∃ m : ℤ, ψ 1 - m ∈ C) :
    A.encard ≤ Y.dg I := by
  have hi := N.ov_down I
  have h0 := Geo.S_ne Y.t₀_pos
  set z₀ : ℂ := ((Y.t₀ / 2 : ℝ) : ℂ) * Complex.I
  have key :
    ∀ s : A,
      ∃ φ,
        Y.Lf (Y.own I) φ ∧
          φ z₀ ∈ Y.ile I ∧
            ∃ a : Pth Y.arch,
              s.val = cl a ∧
                ∃ ψ : unitInterval → ℂ,
                  Continuous ψ ∧
                    (∀ y, ψ y ∈ S (Y.h (Y.own I))) ∧
                      (ψ 0).im = Y.t ∧ φ ∘ ψ = a.val ∧ ψ 1 ∈ C :=
    by
    rintro ⟨s, hs⟩
    obtain ⟨a, h1, h2, ψ, c1, c2, c3, c4, m, c5⟩ := hA s hs
    have hG : ∀ y, Y.G (a.val y) = Y.P (Y.own I) (ψ y) := fun y =>
      by
      have := N.g_Q (N.down I) (ψ y) (by rw [hi]; exact c2 y)
      rw [N.G_eq, ← c4, this, hi]
    obtain ⟨φ, h3, h4⟩ := Y.exists_Lf (c2 0) (hG 0)
    have h5 : ∀ y, φ (ψ y) = a.val y := fun y =>
      Surf.lift_unique Y.cov (isPreconnected_univ (α := unitInterval))
        (h3.1.comp c1.continuousOn fun y _ => c2 y) a.val.continuous.continuousOn
        (fun y _ => by rw [hG y]; exact h3.2 _ (c2 y)) (fun _ _ => Y.off _)
        (mem_univ 0) h4 (mem_univ y)
    obtain ⟨I', -, h6⟩ := h3.isl
    obtain rfl := Y.ile_disj _ _ _ (h6 _ (Y.line_S c3)) (h4 ▸ h2.1)
    refine
      ⟨_, h3.shift m, h6 _ (Geo.add_S h0 m), a, h1, fun y => ψ y - m, by fun_prop,
        fun y => ?_, by simpa using c3, ?_, c5⟩
    · simpa [sub_eq_add_neg] using Geo.add_S (c2 y) (-m)
    · funext y; simp only [comp_apply, sub_add_cancel]; exact h5 y
  choose φ k1 k2 a k3 ψ k4 k5 k6 k7 k8 using key
  let f : A → ↥(Y.ile I ∩ Y.G ⁻¹' {Y.P (Y.own I) z₀}) := fun s =>
    ⟨φ s z₀, k2 s, (k1 s).2 _ (Y.S₂ _ h0)⟩
  have hf : Injective f := fun s s' e =>
    by
    have h1 : EqOn (φ s) (φ s') (S (Y.h (Y.own I))) :=
      (k1 s).eqOn (k1 s') (Y.S₂ _ h0) (congrArg Subtype.val e)
    have e1 : φ s ∘ ψ s' = (a s').val := by rw [← k7 s']; funext y; exact h1 (k5 s' y)
    have h2 : ∀ s, ∀ y, φ s (ψ s y) ∈ Y.arch.S ∅ := fun s y => by
      have := congrFun (k7 s) y; rw [comp_apply] at this; rw [this]; exact (a s).property.1 y
    have h3 : ∀ y, φ s (ψ s' y) = (a s').val y := fun y => congrFun e1 y
    have h4 : ∀ y, φ s (ψ s y) = (a s).val y := fun y => congrFun (k7 s) y
    obtain ⟨J, hJ⟩ := (a s).property.2.2; obtain ⟨J', hJ'⟩ := (a s').property.2.2
    have :=
      (k1 s).seq (k4 s) (k4 s') (k5 s) (k5 s') (h2 s)
        (fun y => by rw [h3]; exact (a s').property.1 y) (k6 s) (k6 s') (J := J) (J' := J')
        (by rw [h4]; exact hJ) (by rw [h3]; exact hJ') (hCP (k8 s))
        (by rw [hC _ (k8 s)]; exact k8 s')
    rw [k7, e1] at this
    exact Subtype.ext ((k3 s).trans ((cl_eq.2 this).trans (k3 s').symm))
  exact (Function.Embedding.encard_le ⟨f, hf⟩).trans (Y.fib I _)

end Mid

/-! ## 27. The projection for the leaves, and the system of paths -/

section Segs
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : Frame F x₀ K n} (o : R.Sheet) {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr} {hn : (n : ZMod p) = 0}
  {E : D.Quads h P} {t₀ η t : ℝ} (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
  (hRU : ∀ i, R.W i ⊆ U) (Z : SegData R hn E t₀ η t)
  {pos : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o}
  (hpos : ∀ ℓ, IsLifts o Z ℓ fun i y => pos (i, ℓ, y))

local notation "𝐘" => geo o hn T H hRU
local notation "𝐍" => mid o hn T H hRU Z.toCovers

/-- `uTgt_down` -/
theorem tgt_sdown (s : USeg 𝐘.arch) : (s.tgt).map (R.down o) = Z.sTgt (𝐍.sdown s) := by
  rcases s.cases with ⟨a, rfl⟩ | ⟨I, rfl⟩
  · obtain ⟨I, hI⟩ := a.property.2.1; obtain ⟨J, hJ⟩ := a.property.2.2
    obtain ⟨O, hO⟩ := 𝐍.Dn_all hI
    rw [𝐍.sdown_cl hI hO, tgt_cl hJ]
    obtain ⟨ψ, c1, c2, c3, c4, c5, rfl⟩ := hO
    refine (Z.sTgt_orb T H (Y := R.down o I) (Y' := R.down o J) (z := ψ 1) c5 ?_).symm
    have h1 : Z.Q (R.down o I) (ψ 1) = R.vp o (a.val 1) := c4 1
    rw [h1]; exact 𝐍.vp_ile J _ hJ.1
  · rfl

/-- `lift_card_up` -/
theorem lift_card_up (I : R.Isl o) (α : Fin D.m × Bool) :
    {s : USeg 𝐘.arch | s.src = I ∧ Z.proj (𝐍.sdown s) = some α}.encard ≤
      Nat.card (R.H I.val.1) :=
  by
  by_cases hα : D.src α = I.val.1
  swap
  · have : {s : USeg 𝐘.arch | s.src = I ∧ Z.proj (𝐍.sdown s) = some α} = ∅ :=
      by
      refine eq_empty_of_forall_notMem fun s hs => hα ?_
      rw [Z.proj_src hs.2, 𝐍.sdown_fst, hs.1]; rfl
    rw [this]; simp
  refine 𝐍.lift_card I _ (C := CC E t α) ?_ ?_ ?_
  · change CC E t α ⊆ SegData.Pre h K P t I.val.1; rw [← hα]; exact CC_sub_Pre H E
  · intro w hw; change Cmp h K P t I.val.1 w = _; rw [← hα]; exact Cmp_CC T H E hw
  · rintro s ⟨h1, h2⟩
    rcases s.cases with ⟨a, rfl⟩ | ⟨J, rfl⟩
    · obtain ⟨I', hI⟩ := a.property.2.1
      obtain rfl : I' = I := (src_cl hI).symm.trans h1
      obtain ⟨O, hO⟩ := 𝐍.Dn_all hI
      rw [𝐍.sdown_cl hI hO] at h2
      obtain ⟨ψ, c1, c2, c3, c4, c5, rfl⟩ := hO
      exact
        ⟨a, rfl, hI, ψ, c1, c2, c3, c4,
          (Z.proj_point (Y := R.down o I') (z := ψ 1) c5 h2).2⟩
    · cases h2

variable {o Z}
/-- `useg_down` -/
theorem useg_down (ℓ : Z.L × Fin (R.deg o)) {i : ℕ} (hi : i < Z.N ℓ.1) :
    𝐍.sdown (useg T H hRU hpos ℓ i) = Z.cls ℓ.1 i :=
  by
  obtain ⟨I, h1, h2⟩ := exists_src T H hRU hpos ℓ hi
  rcases h3 : Z.tgt ℓ.1 i with - | W
  · rw [useg_none T H hRU hpos ℓ h3, isAt_eq T H hRU ℓ h2]
    change (R.down o I, none) = _
    rw [SegData.cls, h3, h1]; rfl
  · have h4 : (Z.tgt ℓ.1 i).isSome := by rw [h3]; rfl
    have hcd := (Z.c_lt_d _ ℓ.1.property i hi).le
    have h5 : ∀ y ∈ Icc (Z.c ℓ.1 i) (Z.d ℓ.1 i), y ∈ Z.J ℓ.1 i := fun y hy =>
      by
      rcases eq_or_lt_of_le hy.2 with h3 | h3
      · rw [h3]; exact Z.J_end _ ℓ.1.property i hi h4
      · exact (Z.J_sub _ ℓ.1.property i hi).1 ⟨hy.1, h3⟩
    have h6 := Z.lift_on _ ℓ.1.property i hi
    rw [useg_some T H hRU hpos ℓ hi h4,
      𝐍.sdown_cl (I := I) (O :=
        orbk (Z.k (R.down o I))
          (connectedComponentIn (𝐘.Pr I.val.1) (Z.lift ℓ.1 i (Z.d ℓ.1 i))))
        (by simpa [sp] using h2) ?_]
    · change (R.down o I, _) = _
      have h7 : I.val.1 = (Z.src ℓ.1 i).val.1 := congrArg (fun W : R.Disk => W.val.1) h1
      rw [SegData.cls, h3, h1, h7]; rfl
    · refine
        ⟨cut (Z.lift ℓ.1 i) (Z.c ℓ.1 i) (Z.d ℓ.1 i), cut_cont hcd (h6.cont.mono h5),
          fun y => ?_, by rw [cut_zero]; exact Z.lift_start _ ℓ.1.property i hi, fun y => ?_, ?_,
          by rw [cut_one]; rfl⟩
      · have := h6.mem _ (h5 _ (cut_mem hcd y)); rw [← h1] at this; exact this
      · have := h6.eq _ (h5 _ (cut_mem hcd y)); rw [← h1] at this
        refine this.trans (gm_vp hpos ℓ (cd_sub ℓ hi (cut_mem hcd y))).symm
      · have := Z.end_Pre H ℓ.1.property hi h4
        rw [← h1] at this
        rw [cut_one]; exact this

/-- the vertices of a lifted leaf -/
def vv (ℓ : Z.L × Fin (R.deg o)) : ℕ → Option (R.Isl o) :=
  vis USeg.src USeg.tgt (useg T H hRU hpos ℓ)

lemma vv_eq (ℓ : Z.L × Fin (R.deg o)) {i : ℕ} (hi : i < Z.N ℓ.1) :
    vv T H hRU hpos ℓ i = some (useg T H hRU hpos ℓ i).src := by
  cases i with
  | zero => rfl
  | succ i => exact uchain T H hRU hpos ℓ hi

include hpos in
/-- the lifted leaves are disjoint embedded paths -/
theorem gm_inj {ℓ ℓ' : Z.L × Fin (R.deg o)} {y y' : ℝ} (hy : y ∈ Icc (Z.a ℓ.1) (Z.b ℓ.1))
    (hy' : y' ∈ Icc (Z.a ℓ'.1) (Z.b ℓ'.1)) (e : gm o Z pos ℓ y = gm o Z pos ℓ' y') :
    ℓ = ℓ' ∧ y = y' :=
  by
  have h1 : lp D.qh (ℓ.1, y) = lp D.qh (ℓ'.1, y') := by
    rw [← gm_vp hpos ℓ hy, ← gm_vp hpos ℓ' hy', e]
  have m1 := leaf_mem (Z.L_sub ℓ.1.property) (ab01 ℓ hy);
  have m2 := leaf_mem (Z.L_sub ℓ'.1.property) (ab01 ℓ' hy')
  have h2 : ℓ.1.val.1 = ℓ'.1.val.1 := by
    by_contra hne
    exact disjoint_left.1 (D.rh.disj _ _ hne) ⟨_, m1, rfl⟩ ⟨_, m2, h1.symm⟩
  have h3 :
    D.qh ℓ.1.val.1 ((ℓ.1.val.2 : ℂ) + y * Complex.I) =
      D.qh ℓ.1.val.1 ((ℓ'.1.val.2 : ℂ) + y' * Complex.I) :=
    by
    refine h1.trans ?_
    change D.qh ℓ'.1.val.1 _ = _; rw [h2]
  have h4 := D.rh.inj _ m1 (by rw [h2]; exact m2) h3
  have h5 : ℓ.1.val.2 = ℓ'.1.val.2 := by simpa using congrArg Complex.re h4
  have h6 : y = y' := by simpa using congrArg Complex.im h4
  obtain ⟨ℓ, i⟩ := ℓ; obtain ⟨ℓ', i'⟩ := ℓ'
  obtain rfl : ℓ = ℓ' := Subtype.ext (Prod.ext h2 h5)
  subst h6
  obtain ⟨j, -, h7⟩ := (hpos ℓ).2 y hy (gm o Z pos (ℓ, i) y) (gm_vp hpos (ℓ, i) hy)
  exact ⟨by rw [h7 i rfl, h7 i' e.symm], rfl⟩

lemma hit_seg (ℓ : Z.L × Fin (R.deg o)) {j : ℕ} (hj : 1 ≤ j)
    (hh : ∃ k ≤ Z.N ℓ.1, j + 1 ≤ #(met (vv T H hRU hpos ℓ) k)) :
    0 < hit (vv T H hRU hpos ℓ) j ∧
      hit (vv T H hRU hpos ℓ) j ≤ Z.N ℓ.1 ∧
        ∀ i < hit (vv T H hRU hpos ℓ) j, (Z.tgt ℓ.1 i).isSome :=
  by
  obtain ⟨k, hk, h1⟩ := hh
  have h2 := hit_le h1
  refine ⟨hit_pos hj ⟨k, h1⟩, h2.trans hk, fun i hi => ?_⟩
  by_contra h3
  have h3' : Z.tgt ℓ.1 i = none := by simpa using h3
  have hiN : i < Z.N ℓ.1 := hi.trans_le (h2.trans hk)
  have h4 := (Z.tgt_none _ ℓ.1.property i hiN h3').1
  obtain ⟨x, h5, -⟩ := hit_new hj ⟨k, h1⟩
  rw [show hit (vv T H hRU hpos ℓ) j = i + 1 by omega] at h5
  have h6 : vv T H hRU hpos ℓ (i + 1) = none := useg_tgt_none T H hRU hpos ℓ h3'
  rw [h6] at h5; cases h5

/-- up to a hit the path is in the surface -/
lemma hit_U (ℓ : Z.L × Fin (R.deg o)) {j : ℕ} (hj : 1 ≤ j)
    (hh : ∃ k ≤ Z.N ℓ.1, j + 1 ≤ #(met (vv T H hRU hpos ℓ) k)) {y : ℝ}
    (hy : y ∈ Icc (Z.c ℓ.1 0) (Z.d ℓ.1 (hit (vv T H hRU hpos ℓ) j - 1))) :
    y ∈ Icc (Z.a ℓ.1) (Z.b ℓ.1) ∧ F^[n] (lp D.qh (ℓ.1, y)) ∈ U :=
  by
  obtain ⟨h1, h2, h3⟩ := hit_seg T H hRU hpos ℓ hj hh
  have hs : y ∈ Icc (Z.a ℓ.1) (Z.b ℓ.1) :=
    Icc_subset_Icc (Z.c_zero _ ℓ.1.property).ge (Z.d_le _ ℓ.1.property _ (by omega)) hy
  refine ⟨hs, ?_⟩
  rw [← gm_G T H hRU hpos ℓ hs]
  refine gm_U T H hRU hpos ℓ hs ?_
  rcases eq_or_lt_of_le hy.2 with h4 | h4
  · obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 (h3 _ (Nat.sub_lt h1 one_pos))
    exact .inr ⟨W, h4 ▸ Z.tgt_mem _ ℓ.1.property _ (by omega) W hW⟩
  · exact .inl (h4.trans_le (Z.d_le _ ℓ.1.property _ (by omega)))

/-- **The lifted leaves form a system of disjoint embedded paths through the islands.** -/
def sys : Sys 𝐘.arch (Z.L × Fin (R.deg o))
    where
  v := vv T H hRU hpos
  len ℓ := Z.N ℓ.1
  γ := gm o Z pos
  c ℓ := Z.c ℓ.1
  d ℓ := Z.d ℓ.1
  dom ℓ := {y | y ∈ Icc (Z.a ℓ.1) (Z.b ℓ.1) ∧ F^[n] (lp D.qh (ℓ.1, y)) ∈ U}
  inj := by
    rintro ⟨ℓ, y⟩ h1 ⟨ℓ', y'⟩ h2 e
    obtain ⟨rfl, rfl⟩ := gm_inj hpos h1.1 h2.1 e; rfl
  sub ℓ j hj hh y hy := hit_U T H hRU hpos ℓ hj hh hy
  wk ℓ j hj
    hh := by
    obtain ⟨h1, h2, h3⟩ := hit_seg T H hRU hpos ℓ hj hh
    have hs :
      Icc (Z.c ℓ.1 0) (Z.d ℓ.1 (hit (vv T H hRU hpos ℓ) j - 1)) ⊆ Icc (Z.a ℓ.1) (Z.b ℓ.1) :=
      Icc_subset_Icc (Z.c_zero _ ℓ.1.property).ge (Z.d_le _ ℓ.1.property _ (by omega))
    refine
      ⟨h1, fun i hi => Z.c_lt_d _ ℓ.1.property i (by omega), fun i hi =>
        Z.d_le_c _ ℓ.1.property i (by omega), fun i hi => ?_, fun i hi => ?_, fun i hi y hy J hJ =>
        ?_, fun i hi y hy J hJ => ?_, (gm_cont hpos ℓ).mono hs, fun y hy => ?_,
        fun y hy J hJ h0 => ?_⟩
    · obtain ⟨I, -, hI⟩ := exists_src T H hRU hpos ℓ (i := i) (by omega)
      exact
        ⟨I, by rw [vv_eq T H hRU hpos ℓ (by omega), useg_src T H hRU hpos ℓ (by omega) hI],
          hI⟩
    · obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 (h3 i hi)
      obtain ⟨I, -, hI⟩ := exists_tgt T H hRU hpos ℓ (by omega) hW
      exact ⟨I, useg_tgt T H hRU hpos ℓ (by omega) (h3 i hi) hI, hI⟩
    · exact seg_free T H hRU hpos ℓ (by omega) hy (𝐘.mem_VV.2 ⟨J, hJ⟩)
    · obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 (h3 i (by omega))
      obtain ⟨I, -, hI⟩ := exists_tgt T H hRU hpos ℓ (by omega) hW
      rw [(pass_up T H hRU hpos ℓ (by omega) hI).1 y hy J hJ]
      exact useg_tgt T H hRU hpos ℓ (by omega) (h3 i (by omega)) hI
    · have h4 := hit_U T H hRU hpos ℓ hj hh hy
      rw [← gm_G T H hRU hpos ℓ h4.1] at h4; exact h4.2
    · have hN := Z.N_pos _ ℓ.1.property
      obtain ⟨I, hI', hI⟩ := exists_src T H hRU hpos ℓ hN
      have h4 : vv T H hRU hpos ℓ 0 = some I := by
        rw [vv_eq T H hRU hpos ℓ hN, useg_src T H hRU hpos ℓ hN hI]
      obtain rfl : I = J := Option.some.inj (h4.symm.trans h0)
      have h5 := disk_of T H hRU hpos ℓ (hs (Ioo_subset_Icc_self hy)) hJ
      rw [hI', Z.src_zero ℓ.1.property] at h5
      have h6 : y ∈ Ioo (Z.a ℓ.1) (Z.b ℓ.1) :=
        ⟨(Z.c_zero _ ℓ.1.property) ▸ hy.1, hy.2.trans_le (Z.d_le _ ℓ.1.property _ (by omega))⟩
      exact (Z.trim _ ℓ.1.property).avoid y h6 _ h5.1 h5.2

/-- **The passages of the lifted leaves** -/
def pas : Pas (sys T H hRU hpos) (USeg 𝐘.arch)
    where
  cls := useg T H hRU hpos
  cls_eq ℓ ℓ' j j' hj hj' hh hh' i i' hi hi'
    e := by
    obtain ⟨h1, h2, h3⟩ := hit_seg T H hRU hpos ℓ hj hh
    obtain ⟨h1', h2', h3'⟩ := hit_seg T H hRU hpos ℓ' hj' hh'
    rw [useg_some T H hRU hpos ℓ (lt_of_lt_of_le hi h2) (h3 i hi),
      useg_some T H hRU hpos ℓ' (lt_of_lt_of_le hi' h2') (h3' i' hi'), cl_eq] at e
    exact e
  Q := 𝐘.ile
  isle_Q I := inter_subset_left
  Q_disj := 𝐘.ile_disj
  Q_S I T' hI := 𝐘.ile_S hI
  gap ℓ j hj hh i
    hi := by
    obtain ⟨h1, h2, h3⟩ := hit_seg T H hRU hpos ℓ hj hh
    have hi1 : i < hit (vv T H hRU hpos ℓ) j := (Nat.lt_succ_self i).trans hi
    have hi2 : i + 1 < Z.N ℓ.1 := lt_of_lt_of_le hi h2
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 (h3 i hi1)
    obtain ⟨I, -, hI⟩ := exists_tgt T H hRU hpos ℓ (by omega) hW
    exact
      ⟨I, useg_tgt T H hRU hpos ℓ (by omega) (h3 i hi1) hI,
        (pass_up T H hRU hpos ℓ hi2 hI).2⟩

end Segs
end MLC.SCov
