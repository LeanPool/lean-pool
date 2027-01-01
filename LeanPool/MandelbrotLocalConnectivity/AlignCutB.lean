/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignCutA

/-!
# Cutting a path at the disks of a later time

The core of the fields `cut` and `whole` of `AmpFinal.Align`, without reference to the definition
of the runs.

Surface `V` with holes `As ⊆ At`, model `ℂ` with holes `Ds ⊆ Dt`, and `k : V \ At → ℂ \ Dt` with
inverse `h`. `Fam V As At W`: disjoint open disks `W i` around the parts `W i ∩ At` of `At`; each
is either
new (`W i` does not meet `As`) or old (`W i ∩ At ⊆ As`).
`Ch W L i δ`: the path `δ` of `V \ As` starts at the disk `i` and is the concatenation of the
paths `L` of `V \ At`, joined in new disks.
`core`: `δ` is homotopic in `V \ As` to a path `δ'` of `V \ At`, and `k ∘ δ'` is homotopic in `ℂ \
Ds` to a concatenation (`AmpFinal.Conc`) of the classes of those paths of `L` that are not
trivial.
-/

@[expose] public section

noncomputable section
open Set Filter Topology unitInterval

namespace MLC.AlignCut
open AlignM (i0 i1 io Rd Ident OTriv OHom OHomV OPath OHtp Beg Iso)
open AmpFinal (Conc Proper)

/-- disjoint disks around the parts of `At`; each is new or old with respect to `As ⊆ At` -/
structure Fam {ι : Type*} (V As At : Set ℂ) (W : ι → Set ℂ) : Prop where
  cell : ∀ i, Surf.Cell (W i)
  disj : ∀ i j, i ≠ j → Disjoint (W i) (W j)
  sub : ∀ i, W i ⊆ V
  cov : At ⊆ ⋃ i, W i
  mono : As ⊆ At
  dich : ∀ i, Disjoint (W i) As ∨ W i ∩ At ⊆ As

variable {ι κ : Type*} {V As At Ds Dt : Set ℂ} {W : ι → Set ℂ} {W' : κ → Set ℂ}
  {h k : ℂ → ℂ} {γ δ : ℝ → ℂ}

open scoped Classical in
/-- where a path that starts at the disk `i` starts, as a path of the surface with holes `As` -/
def Ss (As : Set ℂ) (W : ι → Set ℂ) (i : ι) : Set ℂ := if Disjoint (W i) As then W i else As

/-- a path of `V \ At` from the disk `i` to the disk `j` -/
def Pth (V At : Set ℂ) (W : ι → Set ℂ) (i j : ι) (γ : ℝ → ℂ) : Prop :=
  EHom (V \ At) (W i ∩ At) (W j ∩ At) γ γ

/--
`δ` is a concatenation of the paths `L` of `V \ At` through new disks, up to homotopy in `V \ As`;
it starts at the disk `i` and ends at `As`
-/
inductive Ch (V As At : Set ℂ) (W : ι → Set ℂ) : List (ℝ → ℂ) → ι → (ℝ → ℂ) → Prop
  | single (γ i j) (hγ : Pth V At W i j γ) (hj : ¬Disjoint (W j) As) : Ch V As At W [γ] i γ
  |
  cons (γ i j L δ₀ δ a b m) (hγ : Pth V At W i j γ) (hj : Disjoint (W j) As)
    (hL : Ch V As At W L j δ₀) (ha : Cut (W j) γ a) (hb : Cut (W j) (AlignM.flip δ₀) b)
    (hm : Mid (W j) (a (1 / 3)) (b (1 / 3)) m)
    (e : EHom (V \ As) (Ss As W i) As (St a m b) δ) : Ch V As At W (γ :: L) i δ

namespace Fam
variable (Φ : Fam V As At W)
include Φ

lemma eq_of_mem {i j : ι} {z : ℂ} (h1 : z ∈ W i) (h2 : z ∈ W j) : i = j := by
  classical
  by_contra h; exact disjoint_left.1 (Φ.disj i j h) h1 h2

lemma isOpen (i : ι) : IsOpen (W i) := (Φ.cell i).isOpen

lemma others (i : ι) :
    IsOpen (⋃ j ∈ {j | j ≠ i}, W j) ∧ Disjoint (W i) (⋃ j ∈ {j | j ≠ i}, W j) :=
  ⟨isOpen_biUnion fun j _ => Φ.isOpen j,
    disjoint_iUnion₂_right.2 fun j hj => Φ.disj i j (Ne.symm hj)⟩

omit Φ in
lemma split (i : ι) {z : ℂ} (hz : z ∈ ⋃ j, W j) : z ∈ W i ∨ z ∈ ⋃ j ∈ {j | j ≠ i}, W j := by
  classical
  obtain ⟨j, hj⟩ := mem_iUnion.1 hz
  by_cases h : j = i
  · exact Or.inl (h ▸ hj)
  · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)

lemma iso (i : ι) : Iso (W i ∩ At) At :=
  by
  obtain ⟨h1, h2⟩ := Φ.others i
  exact
    ⟨inter_subset_right, _, _, Φ.isOpen i, h1, inter_subset_left, fun z hz =>
      (split i (Φ.cov hz.1)).resolve_left fun h => hz.2 ⟨h, hz.1⟩, h2⟩

lemma old {i : ι} (h : ¬ Disjoint (W i) As) : W i ∩ At ⊆ As := (Φ.dich i).resolve_left h

lemma sub_Ss (i : ι) : W i ∩ At ⊆ Ss As W i := by
  classical
  unfold Ss; split_ifs with h
  exacts [inter_subset_left, Φ.old h]

lemma compl_mono : V \ At ⊆ V \ As := sdiff_subset_sdiff_right Φ.mono

lemma sub_new {i : ι} (h : Disjoint (W i) As) : W i ⊆ V \ As := fun _ hz =>
  ⟨Φ.sub i hz, disjoint_left.1 h hz⟩

/-- homotopic proper paths have the same ends -/
lemma ends {i j : ι} (h1 : Beg γ (W i ∩ At)) (h2 : Beg (AlignM.flip γ) (W j ∩ At))
    (e : OHomV V At γ δ) : EHom (V \ At) (W i ∩ At) (W j ∩ At) γ δ :=
  by
  obtain ⟨H, k1, k2, k3, k4⟩ := e
  refine
    ⟨H,
      ⟨k1.cont, fun s hs t ht => ⟨k2 s hs t ht, k1.avoid s hs t ht⟩, fun O hO hE =>
        k1.stay_unif (Φ.iso i) i0 (h1.congr fun t ht => (k3 t ht).symm) O hO hE,
        fun O hO hE => ?_⟩,
      k3, k4⟩
  obtain ⟨d, d1, d2⟩ :=
    k1.flip.stay_unif (Φ.iso j) i0 (h2.congr fun t ht => (k3 _ (io ht)).symm) O hO hE
  exact ⟨d, d1, fun s hs t ht hd => by simpa using d2 s hs _ (io ht) hd⟩

omit Φ in
lemma _root_.MLC.AlignCut.EHom.beg {Ω E E' : Set ℂ} (h : EHom Ω E E' γ δ) :
    Beg γ E ∧ Beg (AlignM.flip γ) E' :=
  ⟨fun _ hO hE => h.src hO hE, fun _ hO hE => h.flip.src hO hE⟩

/--
**A trivial path stays at its disk**, and can be pushed into every neighborhood of the hole.
-/
lemma triv_nb {i j : ι} (hγ : Pth V At W i j γ) (ht : OTriv V At γ) {O : Set ℂ}
    (hO : IsOpen O) (hE : W i ∩ At ⊆ O) :
    i = j ∧
      ∃ γ',
        EHom (V \ At) (W i ∩ At) (W i ∩ At) γ γ' ∧ ∀ u ∈ Ioo (0 : ℝ) 1, γ' u ∈ W i ∩ O :=
  by
  obtain ⟨γ', h1, h2'⟩ :=
    ht ((W i ∩ O) ∪ ⋃ j ∈ {j | j ≠ i}, W j) (((Φ.isOpen i).inter hO).union (Φ.others i).1)
      fun z hz => by
      rcases split i (Φ.cov hz) with h | h
      exacts [Or.inl ⟨h, hE ⟨h, hz⟩⟩, Or.inr h]
  have h3 := Φ.ends hγ.beg.1 hγ.beg.2 h1
  have h4 := h3.symm
  obtain ⟨o1, o2⟩ := Φ.others i
  obtain ⟨d, d1, d2⟩ := h4.src (Φ.isOpen i) inter_subset_left
  obtain ⟨d', d1', d2'⟩ := h4.tgt (Φ.isOpen j) inter_subset_left
  have hin : ∀ u ∈ Ioo (0 : ℝ) 1, γ' u ∈ W i :=
    by
    have h5 :=
      (isPreconnected_Ioo.image _ h4.cont).subset_left_of_subset_union (Φ.isOpen i) o1 o2
        (by rintro _ ⟨u, hu, rfl⟩; exact (h2' u hu).imp_left And.left)
        (by
          have hm : min d 1 / 2 ∈ Ioo (0 : ℝ) 1 :=
            ⟨by positivity, by linarith [min_le_right d 1]⟩
          exact
            ⟨_, ⟨_, hm, rfl⟩, d2 _ hm (by linarith [min_le_left d 1, lt_min d1 one_pos])⟩)
    exact fun u hu => h5 ⟨u, hu, rfl⟩
  have hij : i = j :=
    by
    have hm : 1 - min d' 1 / 2 ∈ Ioo (0 : ℝ) 1 :=
      io ⟨by positivity, by linarith [min_le_right d' 1]⟩
    exact
      Φ.eq_of_mem (hin _ hm) (d2' _ hm (by linarith [min_le_left d' 1, lt_min d1' one_pos]))
  subst hij
  exact ⟨rfl, γ', h3, fun u hu => (h2' u hu).resolve_right (disjoint_left.1 o2 (hin u hu))⟩

lemma triv {i j : ι} (hγ : Pth V At W i j γ) (ht : OTriv V At γ) :
    i = j ∧
      ∃ γ', EHom (V \ At) (W i ∩ At) (W i ∩ At) γ γ' ∧ ∀ u ∈ Ioo (0 : ℝ) 1, γ' u ∈ W i :=
  by
  obtain ⟨h1, γ', h2, h3⟩ := Φ.triv_nb hγ ht isOpen_univ (subset_univ _)
  exact ⟨h1, γ', h2, fun u hu => (h3 u hu).1⟩

/-- a path from an old disk that is trivial for the later holes is trivial for the old ones
-/
lemma triv_old {i j : ι} (hi : ¬Disjoint (W i) As) (hγ : Pth V At W i j γ)
    (ht : OTriv V At γ) : OTriv V As γ := fun O hO hE =>
  by
  have h0 := Φ.old hi
  obtain ⟨-, γ', ⟨H, k1, k2, k3⟩, h3⟩ := Φ.triv_nb hγ ht hO (h0.trans hE)
  exact
    ⟨γ',
      ⟨H,
        ⟨k1.cont, fun s hs t ht h => (k1.mem s hs t ht).2 (Φ.mono h), fun Q hQ hF =>
          k1.src Q hQ (h0.trans hF), fun Q hQ hF => k1.tgt Q hQ (h0.trans hF)⟩,
        fun s hs t ht => (k1.mem s hs t ht).1, k2, k3⟩,
      fun u hu => (h3 u hu).2⟩

end Fam

/-! ## The disks of the model that belong to the disks of the surface -/

/-- small neighborhoods of the hole in the disk `i` have a connected end -/
def Thin (At : Set ℂ) (W : ι → Set ℂ) : Prop :=
  ∀ i,
    ∀ O,
      IsOpen O →
        W i ∩ At ⊆ O →
          ∃ O',
            IsOpen O' ∧
              W i ∩ At ⊆ O' ∧ O' ⊆ O ∧ ∀ z ∈ O' \ At, ∀ w ∈ O' \ At, JoinedIn (O \ At) z w

/-- the end at the disk `i` goes to the end at the disk `c` -/
def Tr (V At Dt : Set ℂ) (W : ι → Set ℂ) (W' : κ → Set ℂ) (k : ℂ → ℂ) (i : ι) (c : κ) : Prop :=
  ∀ O, IsOpen O → W' c ∩ Dt ⊆ O → ∃ O', IsOpen O' ∧ W i ∩ At ⊆ O' ∧ ∀ z ∈ O' ∩ (V \ At), k z ∈ O

/-- the data of the two surfaces and of the marking -/
structure Two (V As At Ds Dt : Set ℂ) (W : ι → Set ℂ) (W' : κ → Set ℂ) (h k : ℂ → ℂ) : Prop where
  S : Fam V As At W
  M : Fam univ Ds Dt W'
  X : Ident h k Dt At V
  thin : Thin At W
  /-- the holes of the model are path-connected -/
  pc : ∀ c, ∀ z ∈ W' c ∩ Dt, ∀ w ∈ W' c ∩ Dt, JoinedIn (W' c ∩ Dt) z w
  /-- old ends go to old ends, in both directions -/
  kS : ∀ O, IsOpen O → Ds ⊆ O → ∃ O', IsOpen O' ∧ As ⊆ O' ∧ ∀ z ∈ O' ∩ (V \ At), k z ∈ O
  hS : ∀ O, IsOpen O → As ⊆ O → ∃ O', IsOpen O' ∧ Ds ⊆ O' ∧ ∀ z ∈ O' \ Dt, h z ∈ O

namespace Two
variable (T : Two V As At Ds Dt W W' h k)
include T

omit T in
lemma old_cov {ι : Type*} {V As At : Set ℂ} {W : ι → Set ℂ} (Φ : Fam V As At W) :
    IsOpen (⋃ j ∈ {j | ¬Disjoint (W j) As}, W j) ∧
      As ⊆ ⋃ j ∈ {j | ¬Disjoint (W j) As}, W j :=
  by
  refine ⟨isOpen_biUnion fun j _ => Φ.isOpen j, fun z hz => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (Φ.cov (Φ.mono hz))
  exact mem_iUnion₂.2 ⟨j, fun h => disjoint_left.1 h hj hz, hj⟩

/--
every end of the surface goes to one end of the model, new ones to new ones and old ones to old ones
-/
lemma exists_tr {i : ι} (hne : ∀ O, IsOpen O → W i ∩ At ⊆ O → (O ∩ (V \ At)).Nonempty) :
    ∃ c, Tr V At Dt W W' k i c ∧ (Disjoint (W i) As ↔ Disjoint (W' c) Ds) :=
  by
  classical
  obtain ⟨O₁, a1, a2, a3⟩ := T.X.dn _ (isOpen_iUnion T.M.isOpen) T.M.cov
  obtain ⟨O₂, b1, b2, b3, b4⟩ :=
    T.thin i (O₁ ∩ W i) (a1.inter (T.S.isOpen i))
      (subset_inter (inter_subset_right.trans a2) inter_subset_left)
  obtain ⟨z₀, hz₀, hz₀'⟩ := hne O₂ b1 b2
  obtain ⟨c, hc⟩ := mem_iUnion.1 (a3 z₀ ⟨⟨(b3 hz₀).1, hz₀'.1⟩, hz₀'.2⟩)
  obtain ⟨o1, o2⟩ := T.M.others c
  have hin : ∀ z ∈ O₂ ∩ (V \ At), k z ∈ W' c := fun z hz =>
    by
    obtain ⟨q, hq⟩ := b4 z₀ ⟨hz₀, hz₀'.2⟩ z ⟨hz.1, hz.2.2⟩
    have hqV : ∀ t, q t ∈ V \ At := fun t => ⟨T.S.sub i (hq t).1.2, (hq t).2⟩
    have h1 : Continuous fun t => k (q t) :=
      T.X.kc.comp_continuous (f := fun t => q t) q.continuous hqV
    have h0 : (range (fun t => k (q t)) ∩ W' c).Nonempty := ⟨_, ⟨0, rfl⟩, by simpa using hc⟩
    have h2 :=
      (isPreconnected_range h1).subset_left_of_subset_union (T.M.isOpen c) o1 o2
        (by
          rintro _ ⟨t, rfl⟩
          have h3 : k (q t) ∈ ⋃ j, W' j := a3 (q t) ⟨⟨(hq t).1.1, (hqV t).1⟩, (hq t).2⟩
          exact Fam.split c h3)
        h0
    simpa using h2 ⟨1, rfl⟩
  have tr : Tr V At Dt W W' k i c := fun O hO hE =>
    by
    obtain ⟨O₄, c1, c2, c3⟩ :=
      T.X.dn ((O ∩ W' c) ∪ ⋃ j ∈ {j | j ≠ c}, W' j) ((hO.inter (T.M.isOpen c)).union o1)
        fun z hz => by
        rcases Fam.split c (T.M.cov hz) with h | h
        · exact Or.inl ⟨hE ⟨h, hz⟩, h⟩
        · exact Or.inr h
    refine
      ⟨O₄ ∩ O₂, c1.inter b1, subset_inter (inter_subset_right.trans c2) b2, fun z hz => ?_⟩
    rcases c3 z ⟨⟨hz.1.1, hz.2.1⟩, hz.2.2⟩ with h | h
    · exact h.1
    · exact (disjoint_left.1 o2 (hin z ⟨hz.1.2, hz.2⟩) h).elim
  refine ⟨c, tr, fun hi => ?_, fun hc' => ?_⟩
  · by_contra hc'
    obtain ⟨q1, q2⟩ := old_cov T.S
    obtain ⟨O', r1, r2, r3⟩ := T.hS _ q1 q2
    obtain ⟨O'', s1, s2, s3⟩ := tr O' r1 ((T.M.old hc').trans r2)
    obtain ⟨z, hz, hz'⟩ :=
      hne (O'' ∩ W i) (s1.inter (T.S.isOpen i)) (subset_inter s2 inter_subset_left)
    have h1 := r3 _ ⟨s3 z ⟨hz.1, hz'⟩, T.X.km hz'⟩
    rw [T.X.hk z hz'] at h1
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h1
    exact hj (T.S.eq_of_mem hz.2 hj' ▸ hi)
  · by_contra hi
    obtain ⟨q1, q2⟩ := old_cov T.M
    obtain ⟨O', r1, r2, r3⟩ := T.kS _ q1 q2
    obtain ⟨z, hz, hz'⟩ :=
      hne (O' ∩ O₂) (r1.inter b1) (subset_inter ((T.S.old hi).trans r2) b2)
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 (r3 z ⟨hz.1, hz'⟩)
    exact hj (T.M.eq_of_mem (hin z ⟨hz.2, hz'⟩) hj' ▸ hc')

omit T in
lemma end_ne {i j : ι} (hγ : Pth V At W i j γ) :
    (∀ O, IsOpen O → W i ∩ At ⊆ O → (O ∩ (V \ At)).Nonempty) ∧
      ∀ O, IsOpen O → W j ∩ At ⊆ O → (O ∩ (V \ At)).Nonempty :=
  by
  constructor <;> intro O hO hE
  · obtain ⟨d, d1, d2⟩ := hγ.src hO hE
    have hm : min d 1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith [min_le_right d 1]⟩
    exact ⟨_, d2 _ hm (by linarith [min_le_left d 1, lt_min d1 one_pos]), hγ.mem hm⟩
  · obtain ⟨d, d1, d2⟩ := hγ.tgt hO hE
    have hm : 1 - min d 1 / 2 ∈ Ioo (0 : ℝ) 1 :=
      io ⟨by positivity, by linarith [min_le_right d 1]⟩
    exact ⟨_, d2 _ hm (by linarith [min_le_left d 1, lt_min d1 one_pos]), hγ.mem hm⟩

/-- the class of a path from the disk `i` to the disk `j` -/
lemma read {i j : ι} {c c' : κ} (hγ : Pth V At W i j γ) (h1 : Tr V At Dt W W' k i c)
    (h2 : Tr V At Dt W W' k j c') {x : C(I, ℂ)} (hx : Rd k Dt γ x) :
    x 0 ∈ W' c ∩ Dt ∧
      x 1 ∈ W' c' ∩ Dt ∧ EHom Dtᶜ (W' c ∩ Dt) (W' c' ∩ Dt) (AlignM.op x) fun t => k (γ t) :=
  by
  have h3 : EHom Dtᶜ (W' c ∩ Dt) (W' c' ∩ Dt) (fun t => k (γ t)) fun t => k (γ t) :=
    EHom.map hγ T.X.kc T.X.km h1 h2
  obtain ⟨H, k1, k2, k3⟩ := hx.hom
  have h4 := (T.M.ends h3.beg.1 h3.beg.2 ⟨H, k1, fun _ _ _ _ => trivial, k2, k3⟩).symm
  rw [← compl_eq_univ_sdiff] at h4
  refine ⟨AlignM.beg_land (T.M.iso c) hx.proper.1 h4.beg.1, ?_, h4⟩
  have h5 :=
    AlignM.beg_land (x := AmpFinal.revp x) (T.M.iso c') hx.proper.revp.1
      (h4.beg.2.congr fun t ht => (AlignM.op_revp x ⟨ht.1.le, ht.2.le⟩).symm)
  simpa using h5

end Two

/-! ## The induction -/

lemma Cut.mono {W W₁ : Set ℂ} {a : ℝ → ℂ} (h : Cut W γ a) (hW : W ⊆ W₁) : Cut W₁ γ a := by
  obtain ⟨φ, f1, f2, f3, f4⟩ := h; exact ⟨φ, f1, f2, f3, fun t ht => hW (f4 t ht)⟩

/-- a path put together from three parts -/
lemma St_path {Ω E₁ E₂ X Y Q Q' : Set ℂ} {γ₁ γ₂ a b m : ℝ → ℂ} (h1 : EHom Ω E₁ X γ₁ γ₁)
    (h2 : EHom Ω Y E₂ γ₂ γ₂) (ha : Cut Q γ₁ a) (hb : Cut Q' (AlignM.flip γ₂) b)
    (hm : Mid Ω (a (1 / 3)) (b (1 / 3)) m) : EHom Ω E₁ E₂ (St a m b) (St a m b) :=
  by
  have key :
    ∀ {E₁ X Q : Set ℂ} {γ₁ a : ℝ → ℂ},
      EHom Ω E₁ X γ₁ γ₁ →
        Cut Q γ₁ a →
          ContinuousOn a (Ioc 0 (1 / 3)) ∧
            (∀ t ∈ Ioc (0 : ℝ) (1 / 3), a t ∈ Ω) ∧
              ∀ O,
                IsOpen O → E₁ ⊆ O → ∃ d > 0, ∀ t ∈ Ioc (0 : ℝ) (1 / 3), t < d → a t ∈ O :=
    by
    intro E₁ X Q γ₁ a h1 ⟨φ, f1, f2, f3, _⟩
    have L :=
      lh_cut (W := univ) h1 f1 f1 f2 f2 (fun t ht => (f3 t ht).1) (fun t ht => (f3 t ht).1)
        fun _ _ => trivial
    have e : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), γ₁ ((1 - 0) * φ t + 0 * φ t) = a t := fun t ht => by
      simp [(f3 t ht).2]
    refine
      ⟨(L.cont.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) fun t ht =>
              ⟨i0, ht⟩).congr
          fun t ht => (e t ht).symm,
        fun t ht => e t ht ▸ L.mem 0 i0 t ht, fun O hO hE => ?_⟩
    obtain ⟨d, d1, d2⟩ := L.src O hO hE
    exact ⟨d, d1, fun t ht hd => e t ht ▸ d2 0 i0 t ht hd⟩
  obtain ⟨a1, a2, a3⟩ := key h1 ha
  obtain ⟨b1, b2, b3⟩ := key h2.flip hb
  have r1 : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t ≤ 1 / 3 → t ∈ Ioc (0 : ℝ) (1 / 3) :=
    fun h h' => ⟨h.1, h'⟩
  have r2 : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → 2 / 3 ≤ t → 1 - t ∈ Ioc (0 : ℝ) (1 / 3) :=
    fun h h' => ⟨by linarith [h.2], by linarith⟩
  refine EHom.of ?_ (fun t ht => ?_) (fun O hO hE => ?_) fun O hO hE => ?_
  · refine
      AlignM.glue_on (k := fun t : ℝ => t) continuous_id (c := 1 / 3)
        (a1.mono fun t ht => r1 ht.1 ht.2)
        (AlignM.glue_on (k := fun t : ℝ => t) continuous_id (c := 2 / 3)
          (hm.cont.mono fun t ht => ⟨ht.1.2, ht.2⟩)
          (b1.comp (by fun_prop) fun t ht => r2 ht.1.1 ht.2) ?_)
        ?_
    · rintro t - (rfl : t = 2 / 3); rw [hm.right]; norm_num
    · rintro t - (rfl : t = 1 / 3);
      rw [ite_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3), hm.left]
  · simp only [St]; split_ifs with h h'
    exacts [a2 t (r1 ht h), hm.mem t ⟨(not_le.1 h).le, h'⟩, b2 _ (r2 ht (not_le.1 h').le)]
  · obtain ⟨d, d1, d2⟩ := a3 O hO hE
    refine ⟨min d (1 / 3), lt_min d1 (by norm_num), fun t ht hd => ?_⟩
    have h : t ≤ 1 / 3 := (hd.trans_le (min_le_right _ _)).le
    simp only [St]; rw [ite_eq_left h]; exact d2 t (r1 ht h) (hd.trans_le (min_le_left _ _))
  · obtain ⟨d, d1, d2⟩ := b3 O hO hE
    refine ⟨min d (1 / 3), lt_min d1 (by norm_num), fun t ht hd => ?_⟩
    have h : 1 - t < 1 / 3 := hd.trans_le (min_le_right _ _)
    simp only [St]; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    exact d2 _ (r2 ht (by linarith)) (hd.trans_le (min_le_left _ _))

lemma mid_of_joined {Q : Set ℂ} {z w : ℂ} (h : JoinedIn Q z w) : ∃ m, Mid Q z w m :=
  by
  obtain ⟨q, hq⟩ := h
  refine
    ⟨fun t => q.extend (3 * t - 1), (q.continuous_extend.comp (by fun_prop)).continuousOn,
      fun t ht => ?_, by norm_num, by norm_num⟩
  have h1 : 3 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [Path.extend_apply q h1]; exact hq _

lemma Mid.mono {Q Q' : Set ℂ} {z w : ℂ} {m : ℝ → ℂ} (h : Mid Q z w m) (hQ : Q ⊆ Q') :
    Mid Q' z w m :=
  ⟨h.cont, fun t ht => hQ (h.mem t ht), h.left, h.right⟩

lemma forall₂_right {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ y ∈ l', ∃ x, R x y := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [⟨_, h⟩, ih y hy]

open scoped Classical in
/-- the paths of `L` that are not trivial -/
def nt (V At : Set ℂ) (L : List (ℝ → ℂ)) : List (ℝ → ℂ) := L.filter fun γ => ¬ OTriv V At γ

namespace Two
variable (T : Two V As At Ds Dt W W' h k)
include T

theorem core {L : List (ℝ → ℂ)} {i : ι} {δ : ℝ → ℂ} (hc : Ch V As At W L i δ) : (Disjoint (W i)
    As ∨ ∀ γ, L = [γ] → ¬ OTriv V At γ) →
    ∃ δ', EHom (V \ At) (W i ∩ At) As δ' δ' ∧ EHom (V \ As) (Ss As W i) As δ δ' ∧ ∀ xs,
        List.Forall₂ (Rd k Dt) (nt V At L) xs → ∀ c, Tr V At Dt W W' k i c → (Disjoint (W i)
        As ↔ Disjoint (W' c) Ds) →
      ∃ b, Conc (Dt \ Ds) xs b ∧ b 0 ∈ W' c ∩ Dt ∧ b 1 ∈ Ds ∧ EHom Dsᶜ (Ss Ds W' c)
          Ds (AlignM.op b) fun t => k (δ' t) := by
  classical
  have cm : Dtᶜ ⊆ Dsᶜ := compl_subset_compl.2 T.M.mono
  induction hc with
  | single γ i j hγ hj =>
    intro hi
    have hn : ¬ OTriv V At γ := fun ht => by
      obtain ⟨rfl, -⟩ := T.S.triv hγ ht
      exact hi.elim hj fun h => h γ rfl ht
    refine ⟨γ, hγ.mono subset_rfl subset_rfl (T.S.old hj), hγ.mono T.S.compl_mono (T.S.sub_Ss i)
        (T.S.old hj), fun xs hxs c hc _ => ?_⟩
    have e : nt V At [γ] = [γ] := by simp [nt, hn]
    rw [e] at hxs
    obtain ⟨x, xs', hx, hxs', rfl⟩ := List.forall₂_cons_left_iff.1 hxs
    obtain rfl := List.forall₂_nil_left_iff.1 hxs'
    obtain ⟨c', tr', hc'⟩ := T.exists_tr (end_ne hγ).2
    obtain ⟨h1, h2, h3⟩ := T.read hγ hc tr' hx
    have ho := T.M.old fun h => hj (hc'.2 h)
    exact ⟨x, .single x, h1, ho h2, h3.mono cm (T.M.sub_Ss c) ho⟩
  | cons γ i j L δ₀ δ a b m hγ hj hL ha hb hm e ih =>
    intro hi
    obtain ⟨δ₀', p1, p2, p3⟩ := ih (Or.inl hj)
    have eS : Ss As W j = W j := ite_eq_left hj
    rw [eS] at p2
    have hWΩ := T.S.sub_new hj
    have hγs : EHom (V \ As) (Ss As W i) (W j) γ γ := hγ.mono T.S.compl_mono (T.S.sub_Ss i)
        inter_subset_left
    by_cases ht : OTriv V At γ
    · -- a trivial piece disappears
      obtain ⟨rfl, γ', q1, q2⟩ := T.S.triv hγ ht
      refine ⟨δ₀', p1, ?_, fun xs hxs => p3 xs (by
        have e : nt V At (γ :: L) = nt V At L := by simp [nt, ht]
        rwa [e] at hxs)⟩
      rw [eS] at e ⊢
      have q1' : EHom (V \ As) (W i) (W i) γ γ' := q1.mono T.S.compl_mono inter_subset_left
          inter_subset_left
      obtain ⟨a', ha'⟩ := exists_cut (T.S.isOpen i) q1'.symm subset_rfl
      obtain ⟨b', hb'⟩ := exists_cut (T.S.isOpen i) p2.symm.flip subset_rfl
      obtain ⟨m', hm'⟩ := exists_mid (T.S.cell i) ha'.end_mem hb'.end_mem
      have s1 := join_hom (T.S.cell i) hWΩ subset_rfl q1' p2 ha hb ha' hb' hm hm'
      obtain ⟨φ, f1, f2, f3, f4⟩ := id ha'
      have s2 := restart (T.S.cell i) hWΩ p2.symm.refl_left (c := a') (b := b') (m := m')
        ((q1'.symm.cont.comp (f1.mono Ioc_subset_Icc_self) fun t ht => (f3 t ht).1).congr fun t ht
            => (f3 t ht).2) (fun t ht => by rw [(f3 t ht).2]; exact q2 _ (f3 t ht).1) hb' hm'
      exact (e.symm.trans s1).trans s2
    · obtain ⟨cj, trj, hcj⟩ := T.exists_tr (end_ne hγ).2
      have hcj' : Disjoint (W' cj) Ds := hcj.1 hj
      -- the joint in the annulus around the hole
      obtain ⟨O₁, o1, o2, o3⟩ := trj (W' cj) (T.M.isOpen cj) inter_subset_left
      obtain ⟨O₂, b1, b2, b3, b4⟩ := T.thin j (O₁ ∩ W j) (o1.inter (T.S.isOpen j))
          (subset_inter o2 inter_subset_left)
      obtain ⟨a', ha'⟩ := exists_cut b1 hγ b2
      obtain ⟨b', hb'⟩ := exists_cut b1 p1.flip b2
      have ea : a' (1 / 3) ∈ O₂ \ At := ⟨ha'.end_mem,
        by obtain ⟨φ, -, -, f3, -⟩ := ha'; rw [(f3 _ third).2]; exact (hγ.mem (f3 _ third).1).2⟩
      have eb : b' (1 / 3) ∈ O₂ \ At := ⟨hb'.end_mem,
          by obtain ⟨φ, -, -, f3, -⟩ := hb'; rw [(f3 _
          third).2]; exact (p1.flip.mem (f3 _ third).1).2⟩
      obtain ⟨m', hm'⟩ := mid_of_joined (b4 _ ea _ eb)
      refine ⟨St a' m' b', St_path hγ p1 ha' hb' (hm'.mono fun z hz => ⟨T.S.sub j hz.1.2, hz.2⟩),
          ?_, fun xs hxs c hc hcc => ?_⟩
      · have s1 := join_hom (T.S.cell j) hWΩ subset_rfl hγs p2 ha hb (ha'.mono (b3.trans
          inter_subset_right)) (hb'.mono (b3.trans inter_subset_right)) hm (hm'.mono fun z hz =>
          hz.1.2)
        exact e.symm.trans s1
      · have e : nt V At (γ :: L) = γ :: nt V At L := by simp [nt, ht]
        rw [e] at hxs
        obtain ⟨x, xs', hx, hxs', rfl⟩ := List.forall₂_cons_left_iff.1 hxs
        obtain ⟨y, y1, y2, y3, y4⟩ := p3 xs' hxs' cj trj hcj
        have eS' : Ss Ds W' cj = W' cj := ite_eq_left hcj'
        rw [eS'] at y4
        obtain ⟨x1, x2, x3⟩ := T.read hγ hc trj hx
        obtain ⟨q, hq⟩ := T.pc cj _ x2 _ y2
        let ε : C(I, ℂ) := q.toContinuousMap
        have h1 : x 1 = ε 0 := q.source.symm
        have h2 : ε 1 = y 0 := q.target
        have hε : ∀ t, ε t ∈ W' cj ∩ Dt := hq
        have hy := y1.interior (F₀ := Ds) (F₁ := Dt) disjoint_sdiff_left T.M.mono fun z hz => by
          obtain ⟨γ₁, hγ₁⟩ := forall₂_right hxs' z hz
          exact hγ₁.proper
        refine ⟨AmpFinal.glue x ε y h1 h2, .cons x ε y xs' h1 h2 (fun t => ⟨(hε t).2,
            disjoint_left.1 hcj' (hε t).1⟩) y1, by rw [AmpFinal.glue_zero]; exact x1,
            by rw [AmpFinal.glue_one]; exact y3, ?_⟩
        -- the images of the three parts
        have hkc : ∀ {γ₁ a₁ : ℝ → ℂ}, (∀ t ∈ Ioo (0 : ℝ) 1, γ₁ t ∈ V \ At) → Cut O₂ γ₁ a₁ → Cut
            (W' cj) (fun t => k (γ₁ t)) fun t => k (a₁ t) := by
          rintro γ₁ a₁ hm ⟨φ, f1, f2, f3, f4⟩
          exact ⟨φ, f1, f2, fun t ht => ⟨(f3 t ht).1, congrArg k (f3 t ht).2⟩, fun t ht => o3 _
              ⟨(b3 (f4 t ht)).1, hm t ⟨(f3 _ third).1.1.trans_le ht.1, ht.2⟩⟩⟩
        have hmV : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), m' t ∈ V \ At := fun t ht => ⟨T.S.sub j (hm'.mem
            t ht).1.2, (hm'.mem t ht).2⟩
        have := glue_hom (Ω := Dsᶜ) (T.M.cell cj) (fun z hz => disjoint_left.1 hcj' hz) (E₁ :=
            Ss Ds W' c) (E₂ := Ds) h1 h2 (fun t => (hε t).1) (fun t ht => by
            by_cases h' : t = 1
            · rw [h']; exact disjoint_left.1 hcj' x2.1
            · exact fun h => hx.proper.2.2 t ht h' (T.M.mono h)) (T.M.sub_Ss c x1) (fun t ht => by
            by_cases h' : t = 0
            · rw [h']; exact disjoint_left.1 hcj' y2.1
            · exact hy t h' ht) y3 (x3.mono cm (T.M.sub_Ss c) inter_subset_left) y4 (hkc (fun t ht
                => hγ.mem ht) ha') (hkc (fun t ht => p1.flip.mem ht) hb')
          (m := fun t => k (m' t)) ⟨T.X.kc.comp hm'.cont hmV, fun t ht => o3 _ ⟨(hm'.mem t
              ht).1.1, hmV t ht⟩, congrArg k hm'.left, congrArg k hm'.right⟩
        refine this.congr (fun _ _ => rfl) fun t _ => ?_
        simp only [St]; split_ifs <;> rfl

/-- **The core of `cut` and `whole`.** `δ` starts at an old disk. -/
theorem core_old {L : List (ℝ → ℂ)} {i : ι} {δ : ℝ → ℂ} (hc : Ch V As At W L i δ)
    (hi : ¬Disjoint (W i) As) (hL : ∀ γ, L = [γ] → ¬OTriv V At γ) {xs : List C(I, ℂ)}
    (hxs : List.Forall₂ (Rd k Dt) (nt V At L) xs) :
    ∃ δ' b,
      OPath As δ' ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, δ' t ∈ V \ At) ∧
          OHomV V As δ δ' ∧
            Conc (Dt \ Ds) xs b ∧ Proper Ds b ∧ OHom Ds (AlignM.op b) fun t => k (δ' t) :=
  by
  classical
  obtain ⟨δ', h1, h2, h3⟩ := T.core hc (Or.inr hL)
  have hne : ∀ O, IsOpen O → W i ∩ At ⊆ O → (O ∩ (V \ At)).Nonempty := fun O hO hE =>
    by
    obtain ⟨d, d1, d2⟩ := h1.src hO hE
    have hm : min d 1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith [min_le_right d 1]⟩
    exact ⟨_, d2 _ hm (by linarith [min_le_left d 1, lt_min d1 one_pos]), h1.mem hm⟩
  obtain ⟨c, tr, hcc⟩ := T.exists_tr hne
  obtain ⟨b, b1, b2, b3, b4⟩ := h3 xs hxs c tr hcc
  have hc' : ¬Disjoint (W' c) Ds := fun h => hi (hcc.2 h)
  rw [show Ss As W i = As from ite_eq_right hi] at h2
  rw [show Ss Ds W' c = Ds from ite_eq_right hc'] at b4
  have h1' : EHom (V \ As) As As δ' δ' := h1.mono T.S.compl_mono (T.S.old hi) subset_rfl
  obtain ⟨H, k1, k2, k3⟩ := h2
  obtain ⟨G, g1, g2, g3⟩ := b4
  refine
    ⟨δ', b,
      ⟨h1'.cont, fun t ht => (h1'.mem ht).2, fun O hO hE => h1'.src hO hE, fun O hO hE =>
        h1'.tgt hO hE⟩,
      fun t ht => h1.mem ht,
      ⟨H, ⟨k1.cont, fun s hs t ht => (k1.mem s hs t ht).2, k1.src, k1.tgt⟩, fun s hs t ht =>
        (k1.mem s hs t ht).1, k2, k3⟩,
      b1, ⟨T.M.old hc' b2, b3, fun t h0 h1 h => ?_⟩,
      ⟨G, ⟨g1.cont, g1.mem, g1.src, g1.tgt⟩, g2, g3⟩⟩
  have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne t.property.1 fun h => h0 (Subtype.ext h.symm),
      lt_of_le_of_ne t.property.2 fun h => h1 (Subtype.ext h)⟩
  have := g1.mem 0 i0 _ ht
  rw [g2 _ ht, AlignM.op_coe] at this
  exact this h

end Two
end MLC.AlignCut
