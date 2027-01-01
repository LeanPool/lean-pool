/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverN
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverM

/-! ## 25. The segments of the lifted leaves -/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
open Surf
open Walks (vis met hit)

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

/-- the lifted leaf -/
def gm (pos : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o) (ℓ : Z.L × Fin (R.deg o)) (y : ℝ) :
    R.Sg o :=
  pos (ℓ.2, ℓ.1, y)

variable {Z}

include hpos
variable {o}
variable (ℓ : Z.L × Fin (R.deg o))
omit hpos
lemma ab01 {y : ℝ} (hy : y ∈ Icc (Z.a ℓ.1) (Z.b ℓ.1)) : y ∈ Ioo (0 : ℝ) 1 := hsub Z ℓ.1 hy
include hpos

lemma gm_cont : ContinuousOn (gm o Z pos ℓ) (Icc (Z.a ℓ.1) (Z.b ℓ.1)) := ((hpos ℓ.1).1 ℓ.2).1
lemma gm_vp {y : ℝ} (hy : y ∈ Icc (Z.a ℓ.1) (Z.b ℓ.1)) :
    R.vp o (gm o Z pos ℓ y) = lp D.qh (ℓ.1, y) :=
  ((hpos ℓ.1).1 ℓ.2).2 y hy
lemma gm_G {y : ℝ} (hy : y ∈ Icc (Z.a ℓ.1) (Z.b ℓ.1)) :
    𝐘.G (gm o Z pos ℓ y) = F^[n] (lp D.qh (ℓ.1, y)) :=
  congrArg F^[n] (gm_vp hpos ℓ hy)

lemma isle_of {y : ℝ} (hy : y ∈ Icc (Z.a ℓ.1) (Z.b ℓ.1)) {W : R.Disk}
    (h1 : InDisk R P t W (lp D.qh (ℓ.1, y))) :
    ∃ I, R.down o I = W ∧ gm o Z pos ℓ y ∈ 𝐘.arch.isle I :=
  by
  have h2 : 𝐘.G (gm o Z pos ℓ y) ∈ 𝐘.Vb 𝐘.t W.val.1 := by rw [gm_G T H hRU hpos ℓ hy]; exact h1.2
  obtain ⟨I, hI, h3⟩ := 𝐘.ile_at _ _ (𝐘.Vb_W 𝐘.t_lt' _ h2)
  refine
    ⟨I, disk_unique (z := lp D.qh (ℓ.1, y)) ?_ h1.1, h3, by rw [mem_preimage, hI]; exact h2⟩
  rw [← gm_vp hpos ℓ hy]; exact 𝐍.vp_ile I _ h3

lemma disk_of {y : ℝ} (hy : y ∈ Icc (Z.a ℓ.1) (Z.b ℓ.1)) {I : R.Isl o}
    (h1 : gm o Z pos ℓ y ∈ 𝐘.arch.isle I) : InDisk R P t (R.down o I) (lp D.qh (ℓ.1, y)) :=
  by
  refine ⟨by rw [← gm_vp hpos ℓ hy]; exact 𝐍.vp_ile I _ h1.1, ?_⟩
  rw [← gm_G T H hRU hpos ℓ hy]; exact h1.2

lemma VV_iff {y : ℝ} (hy : y ∈ Icc (Z.a ℓ.1) (Z.b ℓ.1)) :
    𝐘.G (gm o Z pos ℓ y) ∈ 𝐘.VV ↔ ∃ W, InDisk R P t W (lp D.qh (ℓ.1, y)) :=
  by
  rw [𝐘.mem_VV]
  exact
    ⟨fun ⟨I, hI⟩ => ⟨_, disk_of T H hRU hpos ℓ hy hI⟩, fun ⟨W, hW⟩ => by
      obtain ⟨I, -, hI⟩ := isle_of T H hRU hpos ℓ hy hW; exact ⟨I, hI⟩⟩

/-- lifts to the annular covers of the intermediate surface give lifts to those of `Σ` -/
lemma lift_up {c d : ℝ} (hcd : c ≤ d) (hs : Icc c d ⊆ Icc (Z.a ℓ.1) (Z.b ℓ.1)) {W : R.Disk}
    {ψ : ℝ → ℂ} (hψ : LiftOn h Z.Q W (fun y => lp D.qh (ℓ.1, y)) (Icc c d) ψ)
    (h0 : (ψ c).im = t) :
    ∃ I φ,
      𝐘.Lf (𝐘.own I) φ ∧
        (∀ z ∈ S t₀, φ z ∈ 𝐘.ile I) ∧
          (∀ y ∈ Icc c d, φ (ψ y) = gm o Z pos ℓ y) ∧ R.down o I = W :=
  by
  have hc : c ∈ Icc c d := ⟨le_rfl, hcd⟩
  have hG : ∀ y ∈ Icc c d, 𝐘.G (gm o Z pos ℓ y) = 𝐘.P W.val.1 (ψ y) := fun y hy => by
    rw [gm_G T H hRU hpos ℓ (hs hy), ← hψ.eq y hy]; exact Z.g_Q W _ (hψ.mem y hy)
  obtain ⟨φ, h1, h2⟩ := 𝐘.exists_Lf (hψ.mem c hc) (hG c hc)
  obtain ⟨I, hI, h3⟩ := h1.isl
  have hS : ψ c ∈ S t₀ := 𝐘.line_S h0
  have h4 : R.down o I = W := by
    have h5 : ψ c ∈ S t₀ := hS
    have h6 := (Z.low W t₀ H.thin.pos le_rfl).subset ⟨_, h5, rfl⟩
    refine disk_unique (z := Z.Q W (ψ c)) ?_ h6.1.1
    rw [hψ.eq c hc, ← gm_vp hpos ℓ (hs hc), ← h2]
    exact 𝐍.vp_ile I _ (h3 _ hS)
  refine ⟨I, φ, by rw [hI]; exact h1, h3, ?_, h4⟩
  exact
    lift_unique 𝐘.cov isPreconnected_Icc (h1.1.comp hψ.cont hψ.mem)
      ((gm_cont hpos ℓ).mono hs) (fun y hy => by rw [hG y hy]; exact h1.2 _ (hψ.mem y hy))
      (fun y _ => 𝐘.off _) hc h2

lemma gm_U {y : ℝ} (hy : y ∈ Icc (Z.a ℓ.1) (Z.b ℓ.1))
    (h1 : y < Z.b ℓ.1 ∨ ∃ W, InDisk R P t W (lp D.qh (ℓ.1, y))) :
    𝐘.G (gm o Z pos ℓ y) ∈ U := by
  rw [gm_G T H hRU hpos ℓ hy]
  rcases h1 with h1 | ⟨W, hW⟩
  · exact (Z.trim _ ℓ.1.property).dom y ⟨(ab01 ℓ hy).1, h1⟩
  · exact (H.Vc_sub _ hW.2).2

section
variable {i : ℕ} (hi : i < Z.N ℓ.1)
include hi
omit hpos in
lemma cd_sub : Icc (Z.c ℓ.1 i) (Z.d ℓ.1 i) ⊆ Icc (Z.a ℓ.1) (Z.b ℓ.1) :=
  Icc_subset_Icc (Z.le_c _ ℓ.1.property i hi) (Z.d_le _ ℓ.1.property i hi)
omit hpos in
lemma c_mem : Z.c ℓ.1 i ∈ Icc (Z.c ℓ.1 i) (Z.d ℓ.1 i) := ⟨le_rfl, (Z.c_lt_d _ ℓ.1.property i hi).le⟩
omit hpos in
lemma d_mem : Z.d ℓ.1 i ∈ Icc (Z.c ℓ.1 i) (Z.d ℓ.1 i) := ⟨(Z.c_lt_d _ ℓ.1.property i hi).le, le_rfl⟩

lemma seg_free {y : ℝ} (hy : y ∈ Ioo (Z.c ℓ.1 i) (Z.d ℓ.1 i)) : 𝐘.G (gm o Z pos ℓ y) ∉ 𝐘.VV := by
  rw [VV_iff T H hRU hpos ℓ (cd_sub ℓ hi (Ioo_subset_Icc_self hy))]
  rintro ⟨W, hW⟩; exact Z.free _ ℓ.1.property i hi y hy W hW

lemma seg_S0 (h1 : (Z.tgt ℓ.1 i).isSome) {y : ℝ} (hy : y ∈ Icc (Z.c ℓ.1 i) (Z.d ℓ.1 i)) :
    gm o Z pos ℓ y ∈ 𝐘.arch.S ∅ :=
  by
  have hcd := Z.c_lt_d _ ℓ.1.property i hi
  have hs := cd_sub ℓ hi
  have hW : ∀ y ∈ Icc (Z.c ℓ.1 i) (Z.d ℓ.1 i), 𝐘.G (gm o Z pos ℓ y) ∈ U := fun y hy =>
    by
    refine gm_U T H hRU hpos ℓ (hs hy) ?_
    rcases eq_or_lt_of_le hy.2 with h2 | h2
    · obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h1
      exact .inr ⟨W, h2 ▸ Z.tgt_mem _ ℓ.1.property i hi W hW⟩
    · exact .inl (h2.trans_le (Z.d_le _ ℓ.1.property i hi))
  have hc := (gm_cont hpos ℓ).mono hs
  rcases eq_or_lt_of_le hy.1 with h2 | h2
  · subst h2
    refine
      𝐘.S0_lim (hW _ hy) (l := 𝓝[>] _)
        (((hc _ hy).mono_left
          (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hcd) Ioo_subset_Icc_self))))
        ?_
    filter_upwards [Ioo_mem_nhdsGT hcd] with y hy using seg_free T H hRU hpos ℓ hi hy
  rcases eq_or_lt_of_le hy.2 with h3 | h3
  · subst h3
    refine
      𝐘.S0_lim (hW _ hy) (l := 𝓝[<] _)
        (((hc _ hy).mono_left
          (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hcd) Ioo_subset_Icc_self))))
        ?_
    filter_upwards [Ioo_mem_nhdsLT hcd] with y hy using seg_free T H hRU hpos ℓ hi hy
  · exact 𝐘.S0_free (hW y hy) (seg_free T H hRU hpos ℓ hi ⟨h2, h3⟩)

/-- the island where the segment starts -/
lemma exists_src : ∃ I, R.down o I = Z.src ℓ.1 i ∧ gm o Z pos ℓ (Z.c ℓ.1 i) ∈ 𝐘.arch.isle I :=
  isle_of T H hRU hpos ℓ (cd_sub ℓ hi (c_mem ℓ hi)) (Z.src_mem _ ℓ.1.property i hi)

lemma exists_tgt {W : R.Disk} (h1 : Z.tgt ℓ.1 i = some W) :
    ∃ I, R.down o I = W ∧ gm o Z pos ℓ (Z.d ℓ.1 i) ∈ 𝐘.arch.isle I :=
  isle_of T H hRU hpos ℓ (cd_sub ℓ hi (d_mem ℓ hi)) (Z.tgt_mem _ ℓ.1.property i hi W h1)

/-- the lifted segment as a path -/
def sp (h1 : (Z.tgt ℓ.1 i).isSome) : Pth 𝐘.arch :=
  ⟨⟨cut (gm o Z pos ℓ) (Z.c ℓ.1 i) (Z.d ℓ.1 i),
      cut_cont (Z.c_lt_d _ ℓ.1.property i hi).le ((gm_cont hpos ℓ).mono (cd_sub ℓ hi))⟩,
    fun y => seg_S0 T H hRU hpos ℓ hi h1 (cut_mem (Z.c_lt_d _ ℓ.1.property i hi).le y), by
    obtain ⟨I, -, h2⟩ := exists_src T H hRU hpos ℓ hi; exact ⟨I, by simpa using h2⟩, by
    obtain ⟨W, h1⟩ := Option.isSome_iff_exists.1 h1;
    obtain ⟨I, -, h2⟩ := exists_tgt T H hRU hpos ℓ hi h1; exact ⟨I, by simpa using h2⟩⟩
end

open scoped Classical in
/-- the island at a height -/
def isAt (y : ℝ) : R.Isl o :=
  if h1 : ∃ I, gm o Z pos ℓ y ∈ 𝐘.arch.isle I then h1.choose else R.isl o 0 1

omit hpos in
lemma isAt_eq {y : ℝ} {I : R.Isl o} (h1 : gm o Z pos ℓ y ∈ 𝐘.arch.isle I) :
    isAt T H hRU (pos := pos) ℓ y = I :=
  by
  classical
  have h2 : ∃ I, gm o Z pos ℓ y ∈ 𝐘.arch.isle I := ⟨I, h1⟩
  rw [isAt, dite_eq_left h2]
  exact 𝐘.arch.disj _ _ _ h2.choose_spec h1

/-- **The classes of the segments upstairs** -/
def useg (i : ℕ) : USeg 𝐘.arch :=
  if h1 : i < Z.N ℓ.1 ∧ (Z.tgt ℓ.1 i).isSome then cl (sp T H hRU hpos ℓ h1.1 h1.2)
  else .inr (isAt T H hRU (pos := pos) ℓ (Z.c ℓ.1 i))

variable {i : ℕ} (hi : i < Z.N ℓ.1)
include hi

lemma useg_some (h1 : (Z.tgt ℓ.1 i).isSome) :
    useg T H hRU hpos ℓ i = cl (sp T H hRU hpos ℓ hi h1) :=
  dite_eq_left (And.intro hi h1)

omit hi in
lemma useg_none (h1 : Z.tgt ℓ.1 i = none) :
    useg T H hRU hpos ℓ i = .inr (isAt T H hRU (pos := pos) ℓ (Z.c ℓ.1 i)) :=
  dite_eq_right (by simp [h1])

lemma useg_src {I : R.Isl o} (h1 : gm o Z pos ℓ (Z.c ℓ.1 i) ∈ 𝐘.arch.isle I) :
    (useg T H hRU hpos ℓ i).src = I :=
  by
  rcases h2 : Z.tgt ℓ.1 i with - | W
  · rw [useg_none T H hRU hpos ℓ h2]; exact isAt_eq T H hRU ℓ h1
  · rw [useg_some T H hRU hpos ℓ hi (by rw [h2]; rfl)]
    exact src_cl (by simpa [sp] using h1)

lemma useg_tgt (h2 : (Z.tgt ℓ.1 i).isSome) {I : R.Isl o}
    (h1 : gm o Z pos ℓ (Z.d ℓ.1 i) ∈ 𝐘.arch.isle I) :
    (useg T H hRU hpos ℓ i).tgt = some I :=
  by
  rw [useg_some T H hRU hpos ℓ hi h2]
  exact tgt_cl (by simpa [sp] using h1)

omit hi in
lemma useg_tgt_none (h1 : Z.tgt ℓ.1 i = none) : (useg T H hRU hpos ℓ i).tgt = none := by
  rw [useg_none T H hRU hpos ℓ h1]; rfl
omit hi

omit hpos in
lemma dc_sub (hi : i + 1 < Z.N ℓ.1) :
    Icc (Z.d ℓ.1 i) (Z.c ℓ.1 (i + 1)) ⊆ Ico (Z.a ℓ.1) (Z.b ℓ.1) := fun y hy =>
  ⟨((Z.le_c _ ℓ.1.property i (by omega)).trans (Z.c_lt_d _ ℓ.1.property i (by omega)).le).trans
      hy.1,
    hy.2.trans_lt ((Z.c_lt_d _ ℓ.1.property _ hi).trans_le (Z.d_le _ ℓ.1.property _ hi))⟩

/-- **The passages upstairs** -/
theorem pass_up (hi : i + 1 < Z.N ℓ.1) {J : R.Isl o}
    (hJ : gm o Z pos ℓ (Z.d ℓ.1 i) ∈ 𝐘.arch.isle J) :
    (∀ y ∈ Icc (Z.d ℓ.1 i) (Z.c ℓ.1 (i + 1)), ∀ I, gm o Z pos ℓ y ∈ 𝐘.arch.isle I → I = J) ∧
      Rl (𝐘.arch.S { J }) (𝐘.ile J) (gm o Z pos ℓ) (Z.d ℓ.1 i) (Z.c ℓ.1 (i + 1)) :=
  by
  have hs := dc_sub ℓ hi
  have hs' := hs.trans Ico_subset_Icc_self
  have hdc := Z.d_le_c _ ℓ.1.property i hi
  refine
    𝐘.passage hdc ((gm_cont hpos ℓ).mono hs')
      (fun y hy => gm_U T H hRU hpos ℓ (hs' hy) (.inl (hs hy).2)) hJ ?_
      fun c d hc hcd hd h1 h2 h3 => ?_
  · exact (VV_iff T H hRU hpos ℓ (hs' ⟨hdc, le_rfl⟩)).2 ⟨_, Z.src_mem _ ℓ.1.property _ hi⟩
  · have hs2 : Icc c d ⊆ Icc (Z.a ℓ.1) (Z.b ℓ.1) := (Icc_subset_Icc hc hd).trans hs'
    obtain ⟨W, hW⟩ := (VV_iff T H hRU hpos ℓ (hs2 ⟨le_rfl, hcd.le⟩)).1 h1
    obtain ⟨W', hW'⟩ := (VV_iff T H hRU hpos ℓ (hs2 ⟨hcd.le, le_rfl⟩)).1 h2
    have e := Z.pass _ ℓ.1.property i hi c ⟨hc, hcd.le.trans hd⟩ W hW
    have e' := Z.pass _ ℓ.1.property i hi d ⟨hc.trans hcd.le, hd⟩ W' hW'
    obtain rfl : W' = W := e'.trans e.symm
    obtain ⟨ψ, k1, k2, k3⟩ :=
      Z.triv _ ℓ.1.property i (by omega) c d W' hc hcd (by rw [ite_eq_left hi]; exact hd) hW hW'
        fun y hy W'' hW'' =>
        h3 y hy ((VV_iff T H hRU hpos ℓ (hs2 (Ioo_subset_Icc_self hy))).2 ⟨_, hW''⟩)
    obtain ⟨I, φ, l1, l2, l3, l4⟩ := lift_up T H hRU hpos ℓ hcd.le hs2 k1 k2
    refine ⟨_, φ, ψ, l1, k1.cont, fun y hy => ⟨?_, l3 y hy⟩, k2, k3⟩
    have := k1.mem y hy
    rw [← l4] at this; exact this

theorem uchain (hi : i + 1 < Z.N ℓ.1) :
    (useg T H hRU hpos ℓ i).tgt = some (useg T H hRU hpos ℓ (i + 1)).src :=
  by
  have h1 := Z.tgt_src _ ℓ.1.property i hi
  obtain ⟨J, -, hJ⟩ := exists_tgt T H hRU hpos ℓ (by omega) h1
  obtain ⟨I, -, hI⟩ := exists_src T H hRU hpos ℓ hi
  obtain rfl := (pass_up T H hRU hpos ℓ hi hJ).1 _ ⟨Z.d_le_c _ ℓ.1.property i hi, le_rfl⟩ I hI
  rw [useg_tgt T H hRU hpos ℓ (by omega) (by rw [h1]; rfl) hJ,
    useg_src T H hRU hpos ℓ hi hI]

end Segs
end MLC.SCov
