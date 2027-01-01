/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverP
public import LeanPool.MandelbrotLocalConnectivity.CtU

/-!
# The segments of the lifted escaping leaves

After section 25 of `MLC/SurfaceCoverO.lean`, for `EscData` in place of `SegData`: the lifted leaf
`gmS` runs over `[a, s)`, and the last segment, `i + 1 = N`, has no target.
* `isle_of`, `disk_of`, `VV_iff`: the lift is in an island exactly when the leaf is in a thin disk.
* `gm_U`: on `[a, s)` the lift is over `U`; there is no exceptional end point as in `SurfaceCoverO`.
* **`useg`**: the classes of the segments upstairs. For `i + 1 < N` it is the class of the path
  `sp`; for the last segment it is the island at its start.
* **`pass_up`**: between two segments the lift stays near one island. **`uchain`**: a segment
  starts where the one before it ends.
-/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped Finset

noncomputable section
namespace MLC.Ct
open Funnel (S isOpen_S S_mono)
open MLC.Surf MLC.Tw MLC.SCov
open Walks (vis met hit)

section Segs
variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : FrameS F x₀ K n} {o : R.Sheet} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U (K 0) lw Ce} {φ : ℂ → ℂ} {V : Set ℂ}
  {Γ : Lifts D φ V (K n)} {hn : (n : ZMod p) = 0} {t₀ η t : ℝ} (T : StripsS R U h P)
  (H : FineS R U h P t₀ η t) (hRU : ∀ i, R.W i ⊆ U) (hV : V = ft F 0 n ⁻¹' U)
  {Z : EscData R hn h P Γ t₀ η t} {pos : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o}
  (hpos : ∀ ℓ, LiftsS o Z ℓ fun i y => pos (i, ℓ, y)) (ℓ : Z.L × Fin (R.mdeg o))

local notation "𝐘" => geo o T H hRU
local notation "𝐍" => mid o T H hRU Z.toCoversS

include hpos

lemma isle_of {y : ℝ} (hy : y ∈ Ico (Z.a ℓ.1) (Γ.s ℓ.1)) {W : R.Disk}
    (h1 : InDiskS R P t W (Γ.γ (ℓ.1, y))) :
    ∃ I, R.down o I = W ∧ gmS o Z pos ℓ y ∈ 𝐘.arch.isle I :=
  by
  have h2 : 𝐘.G (gmS o Z pos ℓ y) ∈ 𝐘.Vb 𝐘.t W.val.1 :=
    by
    change R.GS o (gmS o Z pos ℓ y) ∈ _
    rw [gmS_G hpos ℓ hy]; exact h1.2
  obtain ⟨I, hI, h3⟩ := 𝐘.ile_at _ _ (𝐘.Vb_W 𝐘.t_lt' _ h2)
  refine
    ⟨I, disk_unique (z := Γ.γ (ℓ.1, y)) ?_ h1.1, h3, by rw [mem_preimage, hI]; exact h2⟩
  rw [← gmS_vp hpos ℓ hy]; exact 𝐍.vp_ile I _ h3

lemma disk_of {y : ℝ} (hy : y ∈ Ico (Z.a ℓ.1) (Γ.s ℓ.1)) {I : R.Isl o}
    (h1 : gmS o Z pos ℓ y ∈ 𝐘.arch.isle I) : InDiskS R P t (R.down o I) (Γ.γ (ℓ.1, y)) :=
  by
  refine ⟨by rw [← gmS_vp hpos ℓ hy]; exact 𝐍.vp_ile I _ h1.1, ?_⟩
  rw [← gmS_G hpos ℓ hy]; exact h1.2

lemma VV_iff {y : ℝ} (hy : y ∈ Ico (Z.a ℓ.1) (Γ.s ℓ.1)) :
    𝐘.G (gmS o Z pos ℓ y) ∈ 𝐘.VV ↔ ∃ W, InDiskS R P t W (Γ.γ (ℓ.1, y)) :=
  by
  rw [𝐘.mem_VV]
  exact
    ⟨fun ⟨I, hI⟩ => ⟨_, disk_of T H hRU hpos ℓ hy hI⟩, fun ⟨W, hW⟩ => by
      obtain ⟨I, -, hI⟩ := isle_of T H hRU hpos ℓ hy hW; exact ⟨I, hI⟩⟩

/-- lifts to the annular covers of the intermediate surface give lifts to those of `Σ` -/
lemma lift_up {c d : ℝ} (hcd : c ≤ d) (hs : Icc c d ⊆ Ico (Z.a ℓ.1) (Γ.s ℓ.1)) {W : R.Disk}
    {ψ : ℝ → ℂ} (hψ : LiftOnS h Z.Q W (fun y => Γ.γ (ℓ.1, y)) (Icc c d) ψ)
    (h0 : (ψ c).im = t) :
    ∃ I φ,
      𝐘.Lf (𝐘.own I) φ ∧
        (∀ z ∈ S t₀, φ z ∈ 𝐘.ile I) ∧
          (∀ y ∈ Icc c d, φ (ψ y) = gmS o Z pos ℓ y) ∧ R.down o I = W :=
  by
  have hc : c ∈ Icc c d := ⟨le_rfl, hcd⟩
  have hG : ∀ y ∈ Icc c d, 𝐘.G (gmS o Z pos ℓ y) = 𝐘.P W.val.1 (ψ y) := fun y hy =>
    by
    change R.GS o (gmS o Z pos ℓ y) = _
    rw [gmS_G hpos ℓ (hs hy), ← hψ.eq y hy]; exact Z.g_Q W _ (hψ.mem y hy)
  obtain ⟨φ, h1, h2⟩ := 𝐘.exists_Lf (hψ.mem c hc) (hG c hc)
  obtain ⟨I, hI, h3⟩ := h1.isl
  have hS : ψ c ∈ S t₀ := 𝐘.line_S h0
  have h4 : R.down o I = W :=
    by
    have h6 := (Z.low W t₀ H.thin.pos le_rfl).subset ⟨_, hS, rfl⟩
    refine disk_unique (z := Z.Q W (ψ c)) ?_ h6.1.1
    rw [hψ.eq c hc, ← gmS_vp hpos ℓ (hs hc), ← h2]
    exact 𝐍.vp_ile I _ (h3 _ hS)
  refine ⟨I, φ, by rw [hI]; exact h1, h3, ?_, h4⟩
  exact
    lift_unique 𝐘.cov isPreconnected_Icc (h1.1.comp hψ.cont hψ.mem)
      ((gmS_cont hpos ℓ).mono hs) (fun y hy => by rw [hG y hy]; exact h1.2 _ (hψ.mem y hy))
      (fun y _ => 𝐘.off _) hc h2

include hV in
/-- the lift is over `U` up to its end -/
lemma gm_U {y : ℝ} (hy : y ∈ Ico (Z.a ℓ.1) (Γ.s ℓ.1)) : 𝐘.G (gmS o Z pos ℓ y) ∈ U := by
  change R.GS o (gmS o Z pos ℓ y) ∈ U
  rw [gmS_G hpos ℓ hy]
  exact hV.subset (Γ.mem _ (Z.L_Lv ℓ.1.property) _ (Z.pos_of _ hy))

omit hpos in
/-- a segment that is not the last one ends before `s` -/
lemma cd_sub {i : ℕ} (hi : i + 1 < Z.N ℓ.1) :
    Icc (Z.c ℓ.1 i) (Z.d ℓ.1 i) ⊆ Ico (Z.a ℓ.1) (Γ.s ℓ.1) := fun _ hy =>
  ⟨(Z.le_c ℓ.1.property i (by omega)).trans hy.1,
    hy.2.trans_lt ((Z.J_sub _ ℓ.1.property i (by omega)).2 (Z.J_end _ ℓ.1.property i hi)).2⟩

omit hpos in
lemma c_mem' {i : ℕ} (hi : i < Z.N ℓ.1) : Z.c ℓ.1 i ∈ Ico (Z.a ℓ.1) (Γ.s ℓ.1) :=
  Z.piece_sub ℓ.1.property hi ⟨le_rfl, Z.c_lt_d _ ℓ.1.property i hi⟩

omit hpos in
lemma d_mem' {i : ℕ} (hi : i + 1 < Z.N ℓ.1) : Z.d ℓ.1 i ∈ Ico (Z.a ℓ.1) (Γ.s ℓ.1) :=
  cd_sub ℓ hi ⟨(Z.c_lt_d _ ℓ.1.property i (by omega)).le, le_rfl⟩

lemma seg_free {i : ℕ} (hi : i < Z.N ℓ.1) {y : ℝ} (hy : y ∈ Ioo (Z.c ℓ.1 i) (Z.d ℓ.1 i)) :
    𝐘.G (gmS o Z pos ℓ y) ∉ 𝐘.VV :=
  by
  rw [VV_iff T H hRU hpos ℓ (Z.piece_sub ℓ.1.property hi (Ioo_subset_Ico_self hy))]
  rintro ⟨W, hW⟩; exact Z.free _ ℓ.1.property i hi y hy W hW

include hV in
lemma seg_S0 {i : ℕ} (hi : i + 1 < Z.N ℓ.1) {y : ℝ} (hy : y ∈ Icc (Z.c ℓ.1 i) (Z.d ℓ.1 i)) :
    gmS o Z pos ℓ y ∈ 𝐘.arch.S ∅ :=
  by
  have hi' : i < Z.N ℓ.1 := by omega
  have hcd := Z.c_lt_d _ ℓ.1.property i hi'
  have hs := cd_sub ℓ hi
  have hW : ∀ y ∈ Icc (Z.c ℓ.1 i) (Z.d ℓ.1 i), 𝐘.G (gmS o Z pos ℓ y) ∈ U := fun y hy =>
    gm_U T H hRU hV hpos ℓ (hs hy)
  have hc := (gmS_cont hpos ℓ).mono hs
  rcases eq_or_lt_of_le hy.1 with h2 | h2
  · subst h2
    refine
      𝐘.S0_lim (hW _ hy) (l := 𝓝[>] _)
        (((hc _ hy).mono_left
          (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT hcd) Ioo_subset_Icc_self))))
        ?_
    filter_upwards [Ioo_mem_nhdsGT hcd] with y hy using seg_free T H hRU hpos ℓ hi' hy
  rcases eq_or_lt_of_le hy.2 with h3 | h3
  · subst h3
    refine
      𝐘.S0_lim (hW _ hy) (l := 𝓝[<] _)
        (((hc _ hy).mono_left
          (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hcd) Ioo_subset_Icc_self))))
        ?_
    filter_upwards [Ioo_mem_nhdsLT hcd] with y hy using seg_free T H hRU hpos ℓ hi' hy
  · exact 𝐘.S0_free (hW y hy) (seg_free T H hRU hpos ℓ hi' ⟨h2, h3⟩)

/-- the island where the segment starts -/
lemma exists_src {i : ℕ} (hi : i < Z.N ℓ.1) :
    ∃ I, R.down o I = Z.src ℓ.1 i ∧ gmS o Z pos ℓ (Z.c ℓ.1 i) ∈ 𝐘.arch.isle I :=
  isle_of T H hRU hpos ℓ (c_mem' ℓ hi) (Z.src_mem _ ℓ.1.property i hi)

/-- the island where it ends -/
lemma exists_tgt {i : ℕ} (hi : i + 1 < Z.N ℓ.1) :
    ∃ I, R.down o I = Z.src ℓ.1 (i + 1) ∧ gmS o Z pos ℓ (Z.d ℓ.1 i) ∈ 𝐘.arch.isle I :=
  isle_of T H hRU hpos ℓ (d_mem' ℓ hi) (Z.tgt_mem _ ℓ.1.property i hi)

/-- the lifted segment as a path -/
def sp {i : ℕ} (hi : i + 1 < Z.N ℓ.1) : Pth 𝐘.arch :=
  ⟨⟨cut (gmS o Z pos ℓ) (Z.c ℓ.1 i) (Z.d ℓ.1 i),
      cut_cont (Z.c_lt_d _ ℓ.1.property i (by omega)).le ((gmS_cont hpos ℓ).mono (cd_sub ℓ hi))⟩,
    fun y => seg_S0 T H hRU hV hpos ℓ hi (cut_mem (Z.c_lt_d _ ℓ.1.property i (by omega)).le y),
    by
      obtain ⟨I, -, h2⟩ := exists_src T H hRU hpos ℓ (i := i) (by omega)
      exact ⟨I, by simpa using h2⟩,
    by obtain ⟨I, -, h2⟩ := exists_tgt T H hRU hpos ℓ hi; exact ⟨I, by simpa using h2⟩⟩

variable (pos) in
omit hpos in
open scoped Classical in
/-- the island at a height -/
def isAt (y : ℝ) : R.Isl o :=
  if h1 : ∃ I, gmS o Z pos ℓ y ∈ 𝐘.arch.isle I then h1.choose else R.isl o 0 1

omit hpos in
lemma isAt_eq {y : ℝ} {I : R.Isl o} (h1 : gmS o Z pos ℓ y ∈ 𝐘.arch.isle I) :
    isAt T H hRU pos ℓ y = I :=
  by
  classical
  have h2 : ∃ I, gmS o Z pos ℓ y ∈ 𝐘.arch.isle I := ⟨I, h1⟩
  rw [isAt, dite_eq_left h2]
  exact 𝐘.arch.disj _ _ _ h2.choose_spec h1

/-- **The classes of the segments upstairs** -/
def useg (i : ℕ) : USeg 𝐘.arch :=
  if h1 : i + 1 < Z.N ℓ.1 then cl (sp T H hRU hV hpos ℓ h1)
  else .inr (isAt T H hRU pos ℓ (Z.c ℓ.1 i))

variable {i : ℕ}

lemma useg_some (hi : i + 1 < Z.N ℓ.1) :
    useg T H hRU hV hpos ℓ i = cl (sp T H hRU hV hpos ℓ hi) :=
  dite_eq_left hi

lemma useg_none (hi : ¬i + 1 < Z.N ℓ.1) :
    useg T H hRU hV hpos ℓ i = .inr (isAt T H hRU pos ℓ (Z.c ℓ.1 i)) :=
  dite_eq_right hi

lemma useg_src {I : R.Isl o} (h1 : gmS o Z pos ℓ (Z.c ℓ.1 i) ∈ 𝐘.arch.isle I) :
    (useg T H hRU hV hpos ℓ i).src = I :=
  by
  by_cases h2 : i + 1 < Z.N ℓ.1
  · rw [useg_some T H hRU hV hpos ℓ h2]
    exact src_cl (by simpa [sp] using h1)
  · rw [useg_none T H hRU hV hpos ℓ h2]; exact isAt_eq T H hRU ℓ h1

lemma useg_tgt (hi : i + 1 < Z.N ℓ.1) {I : R.Isl o}
    (h1 : gmS o Z pos ℓ (Z.d ℓ.1 i) ∈ 𝐘.arch.isle I) :
    (useg T H hRU hV hpos ℓ i).tgt = some I :=
  by
  rw [useg_some T H hRU hV hpos ℓ hi]
  exact tgt_cl (by simpa [sp] using h1)

lemma useg_tgt_none (hi : ¬i + 1 < Z.N ℓ.1) : (useg T H hRU hV hpos ℓ i).tgt = none := by
  rw [useg_none T H hRU hV hpos ℓ hi]; rfl

omit hpos in
lemma dc_sub (hi : i + 1 < Z.N ℓ.1) :
    Icc (Z.d ℓ.1 i) (Z.c ℓ.1 (i + 1)) ⊆ Ico (Z.a ℓ.1) (Γ.s ℓ.1) := fun _ hy =>
  ⟨(d_mem' ℓ hi).1.trans hy.1, hy.2.trans_lt (c_mem' ℓ hi).2⟩

include hV in
/-- **The passages upstairs** -/
theorem pass_up (hi : i + 1 < Z.N ℓ.1) {J : R.Isl o}
    (hJ : gmS o Z pos ℓ (Z.d ℓ.1 i) ∈ 𝐘.arch.isle J) :
    (∀ y ∈ Icc (Z.d ℓ.1 i) (Z.c ℓ.1 (i + 1)),
        ∀ I, gmS o Z pos ℓ y ∈ 𝐘.arch.isle I → I = J) ∧
      Rl (𝐘.arch.S { J }) (𝐘.ile J) (gmS o Z pos ℓ) (Z.d ℓ.1 i) (Z.c ℓ.1 (i + 1)) :=
  by
  have hs := dc_sub ℓ hi
  have hdc := Z.d_le_c _ ℓ.1.property i hi
  refine
    𝐘.passage hdc ((gmS_cont hpos ℓ).mono hs) (fun y hy => gm_U T H hRU hV hpos ℓ (hs hy))
      hJ ?_ fun c d hc hcd hd h1 h2 h3 => ?_
  · exact (VV_iff T H hRU hpos ℓ (hs ⟨hdc, le_rfl⟩)).2 ⟨_, Z.src_mem _ ℓ.1.property _ hi⟩
  · have hs2 : Icc c d ⊆ Ico (Z.a ℓ.1) (Γ.s ℓ.1) := (Icc_subset_Icc hc hd).trans hs
    obtain ⟨W, hW⟩ := (VV_iff T H hRU hpos ℓ (hs2 ⟨le_rfl, hcd.le⟩)).1 h1
    obtain ⟨W', hW'⟩ := (VV_iff T H hRU hpos ℓ (hs2 ⟨hcd.le, le_rfl⟩)).1 h2
    rw [Z.pass _ ℓ.1.property i hi c ⟨hc, hcd.le.trans hd⟩ W hW] at hW
    rw [Z.pass _ ℓ.1.property i hi d ⟨hc.trans hcd.le, hd⟩ W' hW'] at hW'
    obtain ⟨ψ, k1, k2, k3⟩ :=
      Z.triv _ ℓ.1.property i hi c d hc hcd hd hW hW' fun y hy W'' hW'' =>
        h3 y hy ((VV_iff T H hRU hpos ℓ (hs2 (Ioo_subset_Icc_self hy))).2 ⟨_, hW''⟩)
    obtain ⟨I, φ, l1, l2, l3, l4⟩ := lift_up T H hRU hpos ℓ hcd.le hs2 k1 k2
    refine ⟨_, φ, ψ, l1, k1.cont, fun y hy => ⟨?_, l3 y hy⟩, k2, k3⟩
    have := k1.mem y hy
    rw [← l4] at this; exact this

theorem uchain (hi : i + 1 < Z.N ℓ.1) :
    (useg T H hRU hV hpos ℓ i).tgt = some (useg T H hRU hV hpos ℓ (i + 1)).src :=
  by
  obtain ⟨J, -, hJ⟩ := exists_tgt T H hRU hpos ℓ hi
  obtain ⟨I, -, hI⟩ := exists_src T H hRU hpos ℓ hi
  obtain rfl := (pass_up T H hRU hV hpos ℓ hi hJ).1 _ ⟨Z.d_le_c _ ℓ.1.property i hi, le_rfl⟩ I hI
  rw [useg_tgt T H hRU hV hpos ℓ hi hJ, useg_src T H hRU hV hpos ℓ hI]

omit hpos in
lemma cd_J (hi : i + 1 < Z.N ℓ.1) : Icc (Z.c ℓ.1 i) (Z.d ℓ.1 i) ⊆ Z.J ℓ.1 i := fun y hy => by
  rcases eq_or_lt_of_le hy.2 with h3 | h3
  · rw [h3]; exact Z.J_end _ ℓ.1.property i hi
  · exact (Z.J_sub _ ℓ.1.property i (by omega)).1 ⟨hy.1, h3⟩

end Segs
end MLC.Ct
