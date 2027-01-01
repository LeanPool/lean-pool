/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtQ
public import LeanPool.MandelbrotLocalConnectivity.CsE
public import LeanPool.MandelbrotLocalConnectivity.CsF

/-!
# Transport by a conformal map

`Cnf r U U'`: `r` maps the open set `U` conformally onto `U'`. It carries over the annular covers,
the canonical diagram with its quadrilaterals, and the lifts of the leaves, with the same heights
`h i`, the same widths
and the same labels of leaves `(a, x)`.

* `Cnf.cover`, `Cnf.canon`, `Cnf.quads`, `Cnf.lifts`; `Cnf.lifts_esc`: the same leaves escape.
* **`Plane.strips`**: for a tower in the coordinates of the disk (`Plane`), every frame of `F` has
  the annular covers `r 0 ∘ P i` (`StripsS`).
* **`Plane.data`**: a tower, a canonical diagram with quadrilaterals and `N` give all the data in
  the disk: a frame, `StripsS`, a diagram, its quadrilaterals, and lifts whose escaping leaves are
  those that are not `Full`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S isOpen_S S_mono)

/-- `r` maps the open set `U` conformally onto `U'` -/
structure Cnf (r : ℂ → ℂ) (U U' : Set ℂ) : Prop where
  opn : IsOpen U
  hol : DifferentiableOn ℂ r U
  bij : BijOn r U U'

namespace Cnf
variable {r : ℂ → ℂ} {U U' : Set ℂ} (c : Cnf r U U')
include c

lemma img_open {O : Set ℂ} (hO : IsOpen O) (h : O ⊆ U) : IsOpen (r '' O) :=
  Pt.inj_open (c.hol.mono h) (c.bij.injOn.mono h) hO

lemma opn' : IsOpen U' := c.bij.image_eq ▸ c.img_open c.opn subset_rfl

lemma pre_open {O : Set ℂ} (hO : IsOpen O) : IsOpen (U ∩ r ⁻¹' O) :=
  c.hol.continuousOn.isOpen_inter_preimage c.opn hO

lemma inv_mem {w : ℂ} (hw : w ∈ U') : invFunOn r U w ∈ U ∧ r (invFunOn r U w) = w := by
  have : w ∈ r '' U := c.bij.image_eq ▸ hw
  exact ⟨invFunOn_mem this, invFunOn_eq this⟩

lemma inv_eq {z : ℂ} (hz : z ∈ U) : invFunOn r U (r z) = z := c.bij.injOn.leftInvOn_invFunOn hz

lemma inv_cont : ContinuousOn (invFunOn r U) U' :=
  by
  rw [continuousOn_open_iff c.opn']
  intro O hO
  have : U' ∩ invFunOn r U ⁻¹' O = r '' (U ∩ O) :=
    by
    ext w; constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, ⟨(c.inv_mem h1).1, h2⟩, (c.inv_mem h1).2⟩
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩;
      exact ⟨c.bij.mapsTo h1, by rw [mem_preimage, c.inv_eq h1]; exact h2⟩
  rw [this]; exact c.img_open (c.opn.inter hO) inter_subset_left

/-- compact subsets of `U'` come from compact subsets of `U` -/
lemma pre_compact {A : Set ℂ} (hA : IsCompact A) (h : A ⊆ U') :
    ∃ B ⊆ U, IsCompact B ∧ ∀ z ∈ U, r z ∈ A → z ∈ B :=
  by
  refine
    ⟨invFunOn r U '' A, ?_, hA.image_of_continuousOn (c.inv_cont.mono h), fun z hz h1 =>
      ⟨_, h1, c.inv_eq hz⟩⟩
  rintro _ ⟨w, hw, rfl⟩; exact (c.inv_mem (h hw)).1

lemma tendsto_near {A : Set ℂ} (h : A ⊆ U) : Tendsto r (𝓝ˢ A) (𝓝ˢ (r '' A)) :=
  by
  refine Filter.tendsto_def.2 fun O hO => ?_
  obtain ⟨O', h1, h2, h3⟩ := mem_nhdsSet_iff_exists.1 hO
  exact
    mem_nhdsSet_iff_exists.2
      ⟨_, c.pre_open h1, fun z hz => ⟨h hz, h2 (mem_image_of_mem r hz)⟩, fun z hz =>
        h3 hz.2⟩

section Holes
variable {p : ℕ} {K K' : ZMod p → Set ℂ} (hKU : ∀ i, K i ⊆ U) (hK : ∀ i, r '' K i = K' i)
include hKU hK

lemma mem_K {z : ℂ} (hz : z ∈ U) (i : ZMod p) : r z ∈ K' i ↔ z ∈ K i := by
  rw [← hK i]; exact ⟨fun ⟨w, hw, h⟩ => c.bij.injOn (hKU i hw) hz h ▸ hw, fun h => ⟨z, h, rfl⟩⟩

lemma mem_off {z : ℂ} (hz : z ∈ U) : r z ∈ U' \ ⋃ i, K' i ↔ z ∈ U \ ⋃ i, K i := by
  simp only [Set.mem_sdiff, mem_iUnion, c.mem_K hKU hK hz, hz, c.bij.mapsTo hz]

/-- `r` as a homeomorphism of the complements of the islands -/
def homeo : ↥(U \ ⋃ i, K i) ≃ₜ ↥(U' \ ⋃ i, K' i)
    where
  toFun z := ⟨r z, (c.mem_off hKU hK z.property.1).2 z.property⟩
  invFun
    w :=
    ⟨invFunOn r U w,
      (c.mem_off hKU hK (c.inv_mem w.property.1).1).1 (by rw [(c.inv_mem w.property.1).2]; exact
                                                            w.property)⟩
  left_inv z := Subtype.ext (c.inv_eq z.property.1)
  right_inv w := Subtype.ext (c.inv_mem w.property.1).2
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.1
          (c.hol.continuousOn.mono sdiff_subset)).subtype_mk
      _
  continuous_invFun :=
    (continuousOn_iff_continuous_domRestrict.1 (c.inv_cont.mono sdiff_subset)).subtype_mk _

/-- **The annular cover of the image.** -/
theorem cover {i : ZMod p} {h : ℝ} {P : ℂ → ℂ}
    (A : Height.AnnularCover U (⋃ j, K j) (K i) h P) :
    Height.AnnularCover U' (⋃ j, K' j) (K' i) h (fun z => r (P z)) :=
  by
  obtain ⟨hm, hc⟩ := A.cover
  have hmU : MapsTo P (S h) U := fun z hz => (hm hz).1
  have h2 : S (h / 2) ⊆ S h := S_mono (by linarith [A.pos])
  have C := A.collar
  refine
    ⟨A.pos, c.hol.comp A.holo hmU, fun z hz => congrArg r (A.period z hz),
      ⟨fun z hz => (c.mem_off hKU hK (hmU hz)).2 (hm hz),
        hc.homeomorph_comp (c.homeo hKU hK)⟩,
      ?_⟩
  refine
    ⟨?_, ?_, ?_, ?_, fun z hz => congrArg r (C.period z hz), fun z hz w hw e =>
      C.inj z hz w hw (c.bij.injOn (hmU (h2 hz)) (hmU (h2 hw)) e), ?_, ?_, ?_⟩
  · rw [← hK i]; exact C.compact.image_of_continuousOn (c.hol.continuousOn.mono (hKU i))
  · rw [← hK i]; exact C.conn.image r (c.hol.continuousOn.mono (hKU i))
  · exact c.hol.continuousOn.comp C.cont fun z hz => hmU (h2 hz)
  · intro O hO hOo
    rw [← image_image r P]
    exact c.img_open (C.opn O hO hOo) (by rintro _ ⟨z, hz, rfl⟩; exact hmU (h2 (hO hz)))
  · intro z hz h3; exact C.avoid z hz ((c.mem_K hKU hK (hmU (h2 hz)) i).1 h3)
  · intro t t0 th
    rw [← image_image r P, ← hK i, ← image_union]
    exact
      c.img_open (C.nhd t t0 th)
        (union_subset (hKU i) (by rintro _ ⟨z, hz, rfl⟩; exact hmU (h2 (S_mono th.le hz))))
  · intro O hO hKO
    obtain ⟨ε, hε, h3⟩ :=
      C.low _ (c.pre_open hO) fun z hz => ⟨hKU i hz, hKO (hK i ▸ mem_image_of_mem r hz)⟩
    exact ⟨ε, hε, fun z hz h4 => (h3 z hz h4).2⟩

lemma rects {m : ℕ} {X : Fin m → ℝ} {q : Fin m → ℂ → ℂ} (H : Rects (U \ ⋃ i, K i) X q) :
    Rects (U' \ ⋃ i, K' i) X (fun a z => r (q a z))
    where
  nonneg := H.nonneg
  hol a := c.hol.comp (H.hol a) fun z hz => (H.maps a hz).1
  inj a := c.bij.injOn.comp (H.inj a) fun _ hz => (H.maps a hz).1
  maps a z hz := (c.mem_off hKU hK (H.maps a hz).1).2 (H.maps a hz)
  disj a b
    hab := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    exact
      disjoint_left.1 (H.disj a b hab) ⟨z, hz, rfl⟩
        ⟨w, hw, c.bij.injOn (H.maps b hw).1 (H.maps a hz).1 e⟩

variable [NeZero p] {lw : ZMod p → ℝ} {Ce : ℝ}

omit [NeZero p] in
lemma near {i : ZMod p} {O : Set ℂ} (hO : IsOpen O) (h : K' i ⊆ O) :
    IsOpen (U ∩ r ⁻¹' O) ∧ K i ⊆ U ∩ r ⁻¹' O :=
  ⟨c.pre_open hO, fun _ hz => ⟨hKU i hz, h (hK i ▸ mem_image_of_mem r hz)⟩⟩

/--
**The canonical diagram of the image**: the same widths and ends, the rectangles are composed with
`r`.
-/
@[reducible]
def canon (D : Canon U K lw Ce) : Canon U' K' lw Ce
    where
  m := D.m
  n := D.n
  XH := D.XH
  XV := D.XV
  qh a z := r (D.qh a z)
  qv a z := r (D.qv a z)
  rh := c.rects hKU hK D.rh
  rv := c.rects hKU hK D.rv
  hv a
    b := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    exact
      disjoint_left.1 (D.hv a b) ⟨z, hz, rfl⟩
        ⟨w, hw, c.bij.injOn (D.rv.maps b hw).1 (D.rh.maps a hz).1 e⟩
  hs := D.hs
  ht := D.ht
  vs := D.vs
  h_start a x hx O hO
    h :=
    (D.h_start a x hx _ (c.near hKU hK hO h).1 (c.near hKU hK hO h).2).mono fun _ hy => hy.2
  h_end a x hx O hO
    h :=
    (D.h_end a x hx _ (c.near hKU hK hO h).1 (c.near hKU hK hO h).2).mono fun _ hy => hy.2
  v_start a x hx O hO
    h :=
    (D.v_start a x hx _ (c.near hKU hK hO h).1 (c.near hKU hK hO h).2).mono fun _ hy => hy.2
  v_end a x hx A hA
    hAc := by
    obtain ⟨B, h1, h2, h3⟩ := c.pre_compact hAc hA
    filter_upwards [D.v_end a x hx B h1 h2, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with y h4 h5 h6
    exact
      h4
        (h3 _
          (D.rv.maps a
              (show ((x : ℂ) + y * I) ∈ Bx (D.XV a) from
                ⟨by simpa using hx, by simpa using h5⟩)).1
          h6)
  card := D.card
  inc := D.inc
  err := D.err

/-- **Its quadrilaterals**: the same maps `Φ`, for the covers `r ∘ P i`. -/
def quads {D : Canon U K lw Ce} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} (E : D.Quads h P) :
    (c.canon hKU hK D).Quads h (fun i z => r (P i z))
    where
  Φ := E.Φ
  lo := E.lo
  hi := E.hi
  lt := E.lt
  hol := E.hol
  bij := E.bij
  base a w hw := congrArg r (E.base a w hw)
  turn α w hw := congrArg r (E.turn α w hw)
  bot := E.bot
  top := E.top
  out := E.out
  leaf_start := E.leaf_start
  leaf_end := E.leaf_end
  disj := E.disj

/-- **The lifts of the leaves in the image**: `r₁ ∘ γ`, lifts by `r ∘ φ ∘ r₁⁻¹`. -/
def lifts {D : Canon U K lw Ce} {φ r₁ : ℂ → ℂ} {V V' : Set ℂ} {L L' : ZMod p → Set ℂ}
    (c₁ : Cnf r₁ V V') (hLV : ∀ i, L i ⊆ V) (hL : ∀ i, r₁ '' L i = L' i)
    (Γ : Lifts D φ V L) : Lifts (c.canon hKU hK D) (fun w => r (φ (invFunOn r₁ V w))) V' L'
    where
  s := Γ.s
  γ q := r₁ (Γ.γ q)
  s_mem := Γ.s_mem
  dom := Γ.dom
  hol a := c₁.hol.comp (Γ.hol a) fun w hw => Γ.mem (a, w.re) hw.1.1 w.im ⟨hw.1.2.1, hw.2⟩
  mem ℓ hℓ y hy := c₁.bij.mapsTo (Γ.mem ℓ hℓ y hy)
  lift ℓ hℓ y
    hy := by
    change r (φ (invFunOn r₁ V (r₁ (Γ.γ (ℓ, y))))) = r (lp D.qh (ℓ, y))
    rw [c₁.inv_eq (Γ.mem ℓ hℓ y hy), Γ.lift ℓ hℓ y hy]
  start ℓ
    hℓ := by
    change Tendsto _ _ (𝓝ˢ (L' (D.hs ℓ.1)))
    rw [← hL]; exact (c₁.tendsto_near (hLV _)).comp (Γ.start ℓ hℓ)
  fin ℓ
    hℓ := by
    rcases Γ.fin ℓ hℓ with ⟨h1, h2⟩ | h1
    · refine .inl ⟨h1, ?_⟩
      change Tendsto _ _ (𝓝ˢ (L' (D.ht ℓ.1)))
      rw [← hL]; exact (c₁.tendsto_near (hLV _)).comp h2
    · refine .inr fun A hA hAc => ?_
      obtain ⟨B, h2, h3, h4⟩ := c₁.pre_compact hAc hA
      filter_upwards [h1 B h2 h3, Ioo_mem_nhdsLT (Γ.s_mem ℓ hℓ).1] with y h5 h6 h7
      exact h5 (h4 _ (Γ.mem ℓ hℓ y h6) h7)

/-- the same leaves escape -/
theorem lifts_esc {D : Canon U K lw Ce} {φ r₁ : ℂ → ℂ} {V V' : Set ℂ}
    {L L' : ZMod p → Set ℂ} (c₁ : Cnf r₁ V V') (hLV : ∀ i, L i ⊆ V)
    (hL : ∀ i, r₁ '' L i = L' i) (Γ : Lifts D φ V L) :
    (c.lifts hKU hK c₁ hLV hL Γ).Esc = Γ.Esc :=
  by
  ext ℓ
  refine and_congr_right fun hℓ => ⟨fun h A hA hAc => ?_, fun h A hA hAc => ?_⟩
  · have h1 :=
      h (r₁ '' A) (by rw [← c₁.bij.image_eq]; exact image_mono hA)
        (hAc.image_of_continuousOn (c₁.hol.continuousOn.mono hA))
    exact h1.mono fun y hy h2 => hy ⟨_, h2, rfl⟩
  · obtain ⟨B, h2, h3, h4⟩ := c₁.pre_compact hAc hA
    filter_upwards [h B h2 h3, Ioo_mem_nhdsLT (Γ.s_mem ℓ hℓ).1] with y h5 h6 h7
    exact h5 (h4 _ (Γ.mem ℓ hℓ y h6) h7)

end Holes
end Cnf

/-! ## The tower in the disk -/

section Tower
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  {F : ℕ → ℂ → ℂ} {x : ℕ → ℂ} {K : ℕ → ZMod p → Set ℂ} {r : ℕ → ℂ → ℂ}

lemma Plane.cnf (H : Plane U C fs F x K r) (T : Tw.Tower p U C fs is) (k : ℕ) :
    Cnf (r k) (U k) (ball 0 1) :=
  ⟨T.opn k, H.hol k, H.bij k⟩

/-- **The annular covers in the disk.** -/
theorem Plane.strips (H : Plane U C fs F x K r) (T : Tw.Tower p U C fs is) {h : ZMod p → ℝ}
    {P : ZMod p → ℂ → ℂ}
    (hP : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) {n : ℕ}
    (R : FrameS F x K n) : StripsS R (ball 0 1) h (fun i z => r 0 (P i z))
    where
  hU := isOpen_ball
  KU i := by rw [← H.img 0 i, ← (H.bij 0).image_eq]; exact image_mono ((T.holes 0).sub i)
  full := H.full T 0
  cov i := (H.cnf T 0).cover (T.holes 0).sub (H.img 0) (hP i)

omit [NeZero p] in
/-- the disk is its own preimage, at all levels -/
lemma Plane.pre_ft (H : Plane U C fs F x K r) (n : ℕ) : ft F 0 n ⁻¹' ball 0 1 = ball 0 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ft_comp, preimage_comp, ih, H.pre n]

/--
**All the data of the count in the disk.** The diagram `D'` has the same rectangles, widths and
ends as `D`, so its leaves have the same names.
-/
theorem Plane.data (H : Plane U C fs F x K r) (T : Tw.Tower p U C fs is) {h : ZMod p → ℝ}
    {P : ZMod p → ℂ → ℂ}
    (hP : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) {Ce : ℝ}
    (D : Canon (U 0) (C 0) (fun i => 1 / h i) Ce) (E : D.Quads h P) (N : ℕ) :
    ∃ (R : FrameS F x K N) (φ : ℂ → ℂ) (Γ :
      Lifts ((H.cnf T 0).canon (T.holes 0).sub (H.img 0) D) φ (ball 0 1) (K N)),
      (∀ i, R.W i ⊆ ball 0 1) ∧
        StripsS R (ball 0 1) h (fun i z => r 0 (P i z)) ∧
          Nonempty
              (((H.cnf T 0).canon (T.holes 0).sub (H.img 0) D).Quads h
                (fun i z => r 0 (P i z))) ∧
            Γ.Esc = {ℓ | ℓ ∈ Lv D.XH ∧ ¬Full is N D ℓ} :=
  by
  obtain ⟨R, hR⟩ :=
    exists_frameS H.dbl H.cyc (H.full T 0) N isOpen_ball (O' := ball 0 1) fun i => by
      rw [← H.img 0 i, ← (H.bij 0).image_eq]; exact image_mono ((T.holes 0).sub i)
  obtain ⟨Γ⟩ := exists_lifts T ⟨E⟩ hP N
  refine
    ⟨R, _,
      (H.cnf T 0).lifts (T.holes 0).sub (H.img 0) (H.cnf T N) (T.holes N).sub (H.img N) Γ,
      hR, H.strips T hP R, ⟨(H.cnf T 0).quads (T.holes 0).sub (H.img 0) E⟩, ?_⟩
  rw [Cnf.lifts_esc, Γ.esc_eq T]

end Tower
end MLC.Ct
