/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import LeanPool.MandelbrotLocalConnectivity.AmpFinal
public import LeanPool.MandelbrotLocalConnectivity.Surface
public import LeanPool.MandelbrotLocalConnectivity.PrimModel
public import LeanPool.MandelbrotLocalConnectivity.AnnulE

/-!
# The model side of `AmpFinal.Align` for actual maps

* `sys`: the superstable model `f_a`, `p ≥ 2`, as an `AmpFinal.Sys` on the sphere `OnePoint ℂ`;
  `kahn`: it has all the properties `AmpFinal.Kahn`.
* `Mk`, `exists_marking`: Theorem 2.5 and Lemma 2.6 of [Jas26a] for a marked planar pair: the
  homeomorphisms `h_{n,t} : ℂ \ P^{-t}(D) → Uₙ \ F^{-t}(𝒦)` with their inverses, the labels of the
  ends,
  and the homotopies `h_{n,t} ≃ h_{n,t+1}` in `Uₙ \ F^{-t}(𝒦)`, compatible with `F` and `P`.
* `Rd k D γ x`: the class `x`, in the sense of `AmpFinal`, of a path `γ` of the surface.
  `Mk.push`: `F^s` corresponds to `P^s`. `Mk.fill_step`, `Mk.fill_all`: the filling argument (the
  paragraph
  after Lemma 2.6). `harc`, `dj`, `not_trivial`: embedded, disjoint and non-trivial paths, at
  every time `t`.
* `marks_of_marked`: the fields `rev_ne`, `mark`, `mark_arc`, `mark_src`, `mark_rev`, `mark_disj`
  of `Align` for the arcs of `Surf.Canon`.

Hypotheses, all ACCEPTED (labels and references at their definitions): `Annul.Schoenflies`,
`Annul.ExtRiemann`, `Pseudo.CollapseFact`, `BasinJordan`, `OuterArc` (PROVED:
`PlaneArcs.outerArc`), `KahnFact`, `Malnormal`,
`Essential`. NEW: only `Height.Marked`, the conclusion of [Jas26a, Theorem 2.5], where the marking
is used.

Deviation from the paper: in the filling argument the paper changes the homeomorphism inside the
disks that are filled. Here paths are pushed off these disks instead.
-/

@[expose] public section

noncomputable section
open Set Filter Topology unitInterval

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp)

/-! ## 1. Open paths and landed paths -/

section Paths
variable {S : Type*} [TopologicalSpace S] {F : Set S}

/-- gluing along a level set -/
lemma glue_on {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {k : X → ℝ} (hk : Continuous k) {c : ℝ} {f g : X → Y}
    (hf : ContinuousOn f (A ∩ {x | k x ≤ c})) (hg : ContinuousOn g (A ∩ {x | c ≤ k x}))
    (he : ∀ x ∈ A, k x = c → f x = g x) :
    ContinuousOn (fun x => if k x ≤ c then f x else g x) A :=
  by
  have h1 : ContinuousOn (fun x => if k x ≤ c then f x else g x) (A ∩ {x | k x ≤ c}) :=
    hf.congr fun x hx => ite_eq_left hx.2
  have h2 : ContinuousOn (fun x => if k x ≤ c then f x else g x) (A ∩ {x | c ≤ k x}) :=
    hg.congr fun x hx => by
      by_cases h : k x ≤ c
      · exact (ite_eq_left h).trans (he x hx.1 (le_antisymm h hx.2))
      · exact ite_eq_right h
  have c1 : IsClosed {x | k x ≤ c} := isClosed_le hk continuous_const
  have c2 : IsClosed {x | c ≤ k x} := isClosed_le continuous_const hk
  intro x hx
  have e : A = A ∩ {x | k x ≤ c} ∪ A ∩ {x | c ≤ k x} := by
    rw [← inter_union_distrib_left]; exact (inter_eq_left.2 fun y _ => le_total (k y) c).symm
  rw [e]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases h : k x ≤ c
    · exact h1 x ⟨hx, h⟩
    · exact
        continuousWithinAt_of_notMem_closure fun h' =>
          h (c1.closure_subset_iff.2 inter_subset_right h')
  · by_cases h : c ≤ k x
    · exact h2 x ⟨hx, h⟩
    · exact
        continuousWithinAt_of_notMem_closure fun h' =>
          h (c2.closure_subset_iff.2 inter_subset_right h')

/--
An open path of the surface `S \ F` that converges to the holes `F` at both ends, but need not land.
-/
structure OPath (F : Set S) (γ : ℝ → S) : Prop where
  cont : ContinuousOn γ (Ioo 0 1)
  avoid : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ F
  src : ∀ O, IsOpen O → F ⊆ O → ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → γ t ∈ O
  tgt : ∀ O, IsOpen O → F ⊆ O → ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ → γ t ∈ O

/--
A homotopy of open paths, uniform at the ends: the notion of homotopy of proper paths in the open
surface `S \ F`.
-/
structure OHtp (F : Set S) (H : ℝ × ℝ → S) : Prop where
  cont : ContinuousOn H (Icc 0 1 ×ˢ Ioo 0 1)
  avoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∉ F
  src :
    ∀ O,
      IsOpen O →
        F ⊆ O → ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → H (s, t) ∈ O
  tgt :
    ∀ O,
      IsOpen O →
        F ⊆ O → ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ → H (s, t) ∈ O

/-- `γ` and `δ` are homotopic as proper paths of the open surface `S \ F`. -/
def OHom (F : Set S) (γ δ : ℝ → S) : Prop :=
  ∃ H,
    OHtp F H ∧ (∀ t ∈ Ioo (0 : ℝ) 1, H (0, t) = γ t) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, H (1, t) = δ t

lemma i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
lemma i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
lemma ih : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num

lemma OHtp.slice {H : ℝ × ℝ → S} (h : OHtp F H) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    OPath F fun t => H (s, t) :=
  ⟨h.cont.comp (by fun_prop) fun _ ht => ⟨hs, ht⟩, fun t ht => h.avoid s hs t ht,
    (fun O hO hF => by
      obtain ⟨δ, h1, h2⟩ := h.src O hO hF
      exact ⟨δ, h1, fun t ht h3 => h2 s hs t ht h3⟩),
    fun O hO hF => by
      obtain ⟨δ, h1, h2⟩ := h.tgt O hO hF
      exact ⟨δ, h1, fun t ht h3 => h2 s hs t ht h3⟩⟩

lemma OPath.congr {γ δ : ℝ → S} (h : OPath F γ) (e : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = δ t) :
    OPath F δ :=
  ⟨h.cont.congr fun t ht => (e t ht).symm, fun t ht => e t ht ▸ h.avoid t ht, fun O hO hF =>
    by
      obtain ⟨d, h1, h2⟩ := h.src O hO hF
      exact ⟨d, h1, fun t ht h3 => e t ht ▸ h2 t ht h3⟩,
    fun O hO hF => by
      obtain ⟨d, h1, h2⟩ := h.tgt O hO hF
      exact ⟨d, h1, fun t ht h3 => e t ht ▸ h2 t ht h3⟩⟩

lemma OHom.left {γ δ : ℝ → S} (h : OHom F γ δ) : OPath F γ := by
  obtain ⟨H, h1, h2, -⟩ := h; exact (h1.slice i0).congr h2
lemma OHom.right {γ δ : ℝ → S} (h : OHom F γ δ) : OPath F δ := by
  obtain ⟨H, h1, -, h2⟩ := h; exact (h1.slice i1).congr h2

lemma OPath.const {γ : ℝ → S} (h : OPath F γ) : OHtp F fun q => γ q.2 :=
  ⟨h.cont.comp (by fun_prop) fun _ hq => hq.2, fun _ _ t ht => h.avoid t ht,
    fun O hO hF => by obtain ⟨d, h1, h2⟩ := h.src O hO hF; exact ⟨d, h1, fun _ _ => h2⟩,
    fun O hO hF => by obtain ⟨d, h1, h2⟩ := h.tgt O hO hF; exact ⟨d, h1, fun _ _ => h2⟩⟩

lemma OHom.refl {γ : ℝ → S} (h : OPath F γ) : OHom F γ γ :=
  ⟨_, h.const, fun _ _ => rfl, fun _ _ => rfl⟩

lemma OHom.congr {γ δ γ' δ' : ℝ → S} (h : OHom F γ δ) (e : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = γ' t)
    (e' : ∀ t ∈ Ioo (0 : ℝ) 1, δ t = δ' t) : OHom F γ' δ' :=
  by
  obtain ⟨H, h1, h2, h3⟩ := h
  exact ⟨H, h1, fun t ht => (h2 t ht).trans (e t ht), fun t ht => (h3 t ht).trans (e' t ht)⟩

/-- reparametrization of a homotopy in the parameter `s` -/
lemma OHtp.repar {H : ℝ × ℝ → S} (h : OHtp F H) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hm : MapsTo ψ (Icc 0 1) (Icc 0 1)) : OHtp F fun q => H (ψ q.1, q.2) :=
  ⟨h.cont.comp (by fun_prop) fun _ hq => ⟨hm hq.1, hq.2⟩, fun s hs => h.avoid _ (hm hs),
    (fun O hO hF => by
      obtain ⟨d, h1, h2⟩ := h.src O hO hF
      exact ⟨d, h1, fun s hs => h2 _ (hm hs)⟩),
    fun O hO hF => by
      obtain ⟨d, h1, h2⟩ := h.tgt O hO hF
      exact ⟨d, h1, fun s hs => h2 _ (hm hs)⟩⟩

lemma OHom.symm {γ δ : ℝ → S} (h : OHom F γ δ) : OHom F δ γ :=
  by
  obtain ⟨H, h1, h2, h3⟩ := h
  exact
    ⟨_,
      h1.repar (ψ := fun s => 1 - s) (by fun_prop) fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      fun t ht => by simp [h3 t ht], fun t ht => by simp [h2 t ht]⟩

lemma OHom.trans {γ δ ε : ℝ → S} (h : OHom F γ δ) (h' : OHom F δ ε) : OHom F γ ε :=
  by
  obtain ⟨H, h1, h2, h3⟩ := h
  obtain ⟨K, k1, k2, k3⟩ := h'
  have m1 : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → 2 * s ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith [hs.1], by linarith⟩
  have m2 : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ s → 2 * s - 1 ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith, by linarith [hs.2]⟩
  refine
    ⟨fun q => if q.1 ≤ 1 / 2 then H (2 * q.1, q.2) else K (2 * q.1 - 1, q.2),
      ⟨?_, fun s hs t ht => ?_, fun O hO hF => ?_, fun O hO hF => ?_⟩, fun t ht => ?_,
      fun t ht => ?_⟩
  · refine
      glue_on continuous_fst
        (h1.cont.comp (by fun_prop) fun q hq => ⟨m1 _ hq.1.1 hq.2, hq.1.2⟩)
        (k1.cont.comp (by fun_prop) fun q hq => ⟨m2 _ hq.1.1 hq.2, hq.1.2⟩) fun q hq e => ?_
    rw [e]; norm_num; rw [h3 _ hq.2, k2 _ hq.2]
  · dsimp only; split_ifs with h
    · exact h1.avoid _ (m1 s hs h) t ht
    · exact k1.avoid _ (m2 s hs (by linarith)) t ht
  · obtain ⟨d, a1, a2⟩ := h1.src O hO hF
    obtain ⟨d', b1, b2⟩ := k1.src O hO hF
    refine ⟨min d d', lt_min a1 b1, fun s hs t ht hd => ?_⟩
    dsimp only; split_ifs with h
    · exact a2 _ (m1 s hs h) t ht (hd.trans_le (min_le_left _ _))
    · exact b2 _ (m2 s hs (by linarith)) t ht (hd.trans_le (min_le_right _ _))
  · obtain ⟨d, a1, a2⟩ := h1.tgt O hO hF
    obtain ⟨d', b1, b2⟩ := k1.tgt O hO hF
    refine ⟨min d d', lt_min a1 b1, fun s hs t ht hd => ?_⟩
    dsimp only; split_ifs with h
    · exact a2 _ (m1 s hs h) t ht (hd.trans_le (min_le_left _ _))
    · exact b2 _ (m2 s hs (by linarith)) t ht (hd.trans_le (min_le_right _ _))
  · simp [h2 t ht]
  · norm_num; exact k3 t ht

/-- the path run backwards -/
def flip (γ : ℝ → S) (t : ℝ) : S := γ (1 - t)

omit [TopologicalSpace S] in
@[simp] lemma flip_flip (γ : ℝ → S) : flip (flip γ) = γ := by ext t; simp [flip]

lemma io {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 1 - t ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma OHtp.flip {H : ℝ × ℝ → S} (h : OHtp F H) : OHtp F fun q => H (q.1, 1 - q.2) :=
  ⟨h.cont.comp (by fun_prop) fun _ hq => ⟨hq.1, io hq.2⟩, fun s hs t ht =>
    h.avoid s hs _ (io ht), (fun O hO hF => by
      obtain ⟨d, h1, h2⟩ := h.tgt O hO hF
      exact ⟨d, h1, fun s hs t ht h3 => h2 s hs _ (io ht) (by linarith)⟩),
    fun O hO hF => by
      obtain ⟨d, h1, h2⟩ := h.src O hO hF
      exact ⟨d, h1, fun s hs t ht h3 => h2 s hs _ (io ht) (by linarith)⟩⟩

lemma OHom.flip {γ δ : ℝ → S} (h : OHom F γ δ) : OHom F (flip γ) (flip δ) := by
  obtain ⟨H, h1, h2, h3⟩ := h
  exact ⟨_, h1.flip, fun t ht => h2 _ (io ht), fun t ht => h3 _ (io ht)⟩

lemma OPath.flip {γ : ℝ → S} (h : OPath F γ) : OPath F (flip γ) := (OHom.refl h).flip.left

/-! ### Landed paths -/

/-- a path as a function on the line -/
def op (a : C(I, S)) (t : ℝ) : S := a (projIcc 0 1 zero_le_one t)

lemma op_cont (a : C(I, S)) : Continuous (op a) := a.continuous.comp continuous_projIcc
lemma op_coe (a : C(I, S)) (t : I) : op a t = a t := by rw [op, projIcc_val]
lemma op_of {a : C(I, S)} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : op a t = a ⟨t, ht⟩ := op_coe a ⟨t, ht⟩
@[simp] lemma op_zero (a : C(I, S)) : op a 0 = a 0 := op_coe a 0
@[simp] lemma op_one (a : C(I, S)) : op a 1 = a 1 := op_coe a 1

lemma op_revp (a : C(I, S)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : op (revp a) t = flip (op a) t := by
  have h : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [op_of ht, flip, op_of h]; rfl

/-- `K` is a homotopy of proper paths, as a function on the plane -/
structure LHtp (F : Set S) (K : ℝ × ℝ → S) : Prop where
  cont : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1)
  avoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, K (s, t) ∉ F
  zero : ∀ s ∈ Icc (0 : ℝ) 1, K (s, 0) ∈ F
  one : ∀ s ∈ Icc (0 : ℝ) 1, K (s, 1) ∈ F

/-- a continuous function on `[0,1]` as a path -/
def pathOf (γ : ℝ → S) (h : ContinuousOn γ (Icc 0 1)) : C(I, S) :=
  ⟨fun t => γ t, h.comp_continuous continuous_subtypeVal fun t => t.property⟩

lemma op_pathOf {γ : ℝ → S} (h : ContinuousOn γ (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : op (pathOf γ h) t = γ t :=
  op_of ht

lemma proper_pathOf {γ : ℝ → S} (h : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 ∈ F) (h1 : γ 1 ∈ F)
    (h2 : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ F) : Proper F (pathOf γ h) :=
  ⟨h0, h1, fun t ht ht' =>
    h2 t
      ⟨lt_of_le_of_ne t.property.1 fun h => ht (Subtype.ext h.symm),
        lt_of_le_of_ne t.property.2 fun h => ht' (Subtype.ext h)⟩⟩

lemma proper_op {a : C(I, S)} (h : Proper F a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    op a t ∉ F := by
  rw [op_of ⟨ht.1.le, ht.2.le⟩]
  exact
    h.2.2 _ (fun h => ht.1.ne' (congrArg Subtype.val h)) fun h =>
      ht.2.ne (congrArg Subtype.val h)

lemma LHtp.slice {K : ℝ × ℝ → S} (h : LHtp F K) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun t => K (s, t)) (Icc 0 1) :=
  h.cont.comp (by fun_prop) fun _ ht => ⟨hs, ht⟩

lemma LHtp.hom {K : ℝ × ℝ → S} (h : LHtp F K) {a b : C(I, S)}
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, K (0, t) = op a t)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, K (1, t) = op b t) : Hom F a b :=
  AmpFinal.hom_iff.2
    ⟨⟨fun q => K (q.1, q.2), h.cont.comp_continuous (by fun_prop) fun q => ⟨q.1.property,
        q.2.property⟩⟩,
      fun t => (h0 t t.property).trans (op_coe a t), fun t => (h1 t t.property).trans (op_coe b t),
      fun s => proper_pathOf (h.slice s.property) (h.zero s s.property) (h.one s s.property)
          (h.avoid s s.property)⟩

/-- a compact family of points in an open set at time `0` stays in it for a short time -/
lemma tube {K : ℝ × ℝ → S} (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1)) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) {O : Set S} (hO : IsOpen O)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, K (s, c) ∈ O) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - c| < δ → K (s, t) ∈ O :=
  by
  let k : I × I → S := fun q => K (q.1, q.2)
  have hk : Continuous k := hK.comp_continuous (by fun_prop) fun q => ⟨q.1.property, q.2.property⟩
  obtain ⟨u, v, -, hv, h1, h2, h3⟩ :=
    generalized_tube_lemma (isCompact_univ (X := I))
      (isCompact_singleton (x := (⟨c, hc⟩ : I))) (hO.preimage hk)
      (by rintro ⟨s, t⟩ ⟨-, ht⟩; obtain rfl : t = ⟨c, hc⟩ := ht; exact h s s.property)
  obtain ⟨δ, hδ, h4⟩ := Metric.isOpen_iff.1 hv ⟨c, hc⟩ (h2 rfl)
  exact
    ⟨δ, hδ, fun s hs t ht hd =>
      h3
        (show ((⟨s, hs⟩, ⟨t, ht⟩) : I × I) ∈ u ×ˢ v from
          ⟨h1 trivial, h4 (by rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq])⟩)⟩

lemma LHtp.toOHtp {K : ℝ × ℝ → S} (h : LHtp F K) : OHtp F K :=
  ⟨h.cont.mono (prod_mono_right Ioo_subset_Icc_self), h.avoid, fun O hO hF =>
    by
    obtain ⟨d, h1, h2⟩ := tube h.cont i0 hO fun s hs => hF (h.zero s hs)
    exact
      ⟨d, h1, fun s hs t ht hd =>
        h2 s hs t ⟨ht.1.le, ht.2.le⟩ (by rwa [sub_zero, abs_of_pos ht.1])⟩,
    fun O hO hF =>
    by
    obtain ⟨d, h1, h2⟩ := tube h.cont i1 hO fun s hs => hF (h.one s hs)
    exact
      ⟨d, h1, fun s hs t ht hd =>
        h2 s hs t ⟨ht.1.le, ht.2.le⟩
          (by rwa [abs_sub_comm, abs_of_pos (by linarith [ht.2])])⟩⟩

/-- a homotopy of `AmpFinal` as a function on the plane -/
lemma Hom.toLHtp {a b : C(I, S)} (h : Hom F a b) :
    ∃ K, LHtp F K ∧ (∀ t, K (0, t) = op a t) ∧ ∀ t, K (1, t) = op b t :=
  by
  obtain ⟨H, h0, h1, h2⟩ := AmpFinal.hom_iff.1 h
  have hp := fun s => h2 s
  refine
    ⟨fun q => H (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2),
      ⟨Continuous.continuousOn
          (H.continuous.comp
            ((continuous_projIcc.comp continuous_fst).prodMk
              (continuous_projIcc.comp continuous_snd))),
        fun s hs t ht => ?_, fun s hs => ?_, fun s hs => ?_⟩,
      fun t => ?_, fun t => ?_⟩
  · exact proper_op (hp _) ht
  · have := (hp (projIcc 0 1 zero_le_one s)).1; simpa using this
  · have := (hp (projIcc 0 1 zero_le_one s)).2.1; simpa using this
  · simp [op, h0]
  · simp [op, h1]

lemma Hom.ohom {a b : C(I, S)} (h : Hom F a b) : OHom F (op a) (op b) := by
  obtain ⟨K, h1, h2, h3⟩ := Hom.toLHtp h
  exact ⟨K, h1.toOHtp, fun t _ => h2 t, fun t _ => h3 t⟩

lemma opath_op {a : C(I, S)} (h : Proper F a) : OPath F (op a) :=
  (Hom.ohom (AmpFinal.Hom.refl h)).left

end Paths
end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp)

/-! ## 2. Collars and landing -/

section Coll
variable {S : Type*} [TopologicalSpace S] {F : Set S} {C : Type*} [TopologicalSpace C]

/--
`N \ int F` is a product `C × [0,1]` with `C × 0` on the boundary of the closed set `F`: `e` is
the product structure, with inverse `(θ, r)`.
-/
structure Collar (F N : Set S) (e : C × ℝ → S) (θ : S → C) (r : S → ℝ) : Prop where
  e_cont : ContinuousOn e (univ ×ˢ Icc 0 1)
  e_zero : ∀ c, e (c, 0) ∈ F
  e_pos : ∀ c, ∀ ρ ∈ Ioc (0 : ℝ) 1, e (c, ρ) ∈ N \ F
  e_small : ∀ O, IsOpen O → F ⊆ O → ∃ δ > 0, ∀ c, ∀ ρ ∈ Ioc (0 : ℝ) 1, ρ < δ → e (c, ρ) ∈ O
  θ_cont : ContinuousOn θ (N \ interior F)
  r_cont : ContinuousOn r (N \ interior F)
  r_zero : ∀ x ∈ F \ interior F, r x = 0
  r_pos : ∀ x ∈ N \ F, r x ∈ Ioc (0 : ℝ) 1
  right : ∀ x ∈ N \ interior F, e (θ x, r x) = x
  left : ∀ c, ∀ ρ ∈ Icc (0 : ℝ) 1, θ (e (c, ρ)) = c ∧ r (e (c, ρ)) = ρ
  front : F \ interior F ⊆ N
  nhd : ∀ δ > 0, ∃ O, IsOpen O ∧ F ⊆ O ∧ ∀ x ∈ O \ F, x ∈ N ∧ r x < δ

variable {N : Set S} {e : C × ℝ → S} {θ : S → C} {r : S → ℝ} (X : Collar F N e θ r)
include X

lemma Collar.r_mem {x : S} (h : x ∈ N \ interior F) : r x ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases hF : x ∈ F
  · rw [X.r_zero x ⟨hF, h.2⟩]; exact i0
  · exact Ioc_subset_Icc_self (X.r_pos x ⟨h.1, hF⟩)

omit X in
lemma sub_int : N \ F ⊆ N \ interior F := sdiff_subset_sdiff_right interior_subset

/-- a short initial piece of an open path lies in the collar -/
lemma Collar.start {H : ℝ × ℝ → S} (h : OHtp F H) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0,
      ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → H (s, t) ∈ N \ F ∧ r (H (s, t)) < ε :=
  by
  obtain ⟨O, h1, h2, h3⟩ := X.nhd ε hε
  obtain ⟨δ, h4, h5⟩ := h.src O h1 h2
  refine ⟨δ, h4, fun s hs t ht hd => ?_⟩
  have h6 := h3 _ ⟨h5 s hs t ht hd, h.avoid s hs t ht⟩
  exact ⟨⟨h6.1, h.avoid s hs t ht⟩, h6.2⟩

/-- the point `γ 0` of a path that leaves `F` at once is in the collar -/
lemma Collar.land_mem {γ : ℝ → S} (hc : ContinuousOn γ (Ico 0 1)) (h0 : γ 0 ∈ F)
    (ha : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ F) : γ 0 ∈ N \ interior F :=
  by
  have h1 : γ 0 ∉ interior F := fun h =>
    by
    have h2 : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) :=
      ((hc 0 ⟨le_rfl, one_pos⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Ico_self)).mono_left
        (by rw [nhdsWithin_Ioo_eq_nhdsGT one_pos])
    obtain ⟨t, h3, h4⟩ :=
      ((h2.eventually (isOpen_interior.mem_nhds h)).and
          (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ha t h4 (interior_subset h3)
  exact ⟨X.front ⟨h0, h1⟩, h1⟩

omit X in
/-- slide the end to the point of the boundary next to `γ t₀` -/
def slide (e : C × ℝ → S) (θ : S → C) (r : S → ℝ) (γ : ℝ → S) (t₀ : ℝ) (q : ℝ × ℝ) : S :=
  if q.2 ≤ t₀ then
    e (θ (γ (max q.2 (q.1 * t₀))), (1 - q.1) * r (γ q.2) + q.1 * (q.2 / t₀ * r (γ t₀)))
  else γ q.2

variable {γ : ℝ → S} {t₀ : ℝ}

omit X in
lemma max_mem (ht₀ : 0 < t₀) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≤ t₀) :
    max t (s * t₀) ≤ t₀ :=
  max_le ht (mul_le_of_le_one_left ht₀.le hs.2)

omit X in
lemma comb_mem {s u v : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Ioc (0 : ℝ) 1)
    (hv : v ∈ Ioc (0 : ℝ) 1) : (1 - s) * u + s * v ∈ Ioc (0 : ℝ) 1 :=
  by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := hu
  obtain ⟨h5, h6⟩ := hv
  constructor
  · rcases h1.eq_or_lt with h | h
    · rw [← h]; simpa using h3
    · have : 0 ≤ (1 - s) * u := mul_nonneg (by linarith) h3.le
      have : 0 < s * v := mul_pos h h5
      linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4),
      mul_nonneg h1 (sub_nonneg.2 h6)]

omit X in
lemma div_mem {u t : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (ht : 0 < t) (ht' : t ≤ t₀) :
    t / t₀ * u ∈ Ioc (0 : ℝ) 1 :=
  by
  have h0 : 0 < t₀ := ht.trans_le ht'
  have h1 : t / t₀ ≤ 1 := (div_le_one h0).2 ht'
  have h2 : 0 < t / t₀ := div_pos ht h0
  exact ⟨mul_pos h2 hu.1, (mul_le_of_le_one_left hu.1.le h1).trans hu.2⟩

omit X [TopologicalSpace S] [TopologicalSpace C] in
lemma slide_zero {t : ℝ} (ht : 0 < t) (h : ∀ t ∈ Ioc 0 t₀, e (θ (γ t), r (γ t)) = γ t) :
    slide e θ r γ t₀ (0, t) = γ t := by
  unfold slide; split_ifs with h1
  · simp only [zero_mul, max_eq_left ht.le, sub_zero, one_mul, add_zero]; exact h t ⟨ht, h1⟩
  · rfl

/-- the slid homotopy -/
lemma Collar.slide_ohtp (hγ : OPath F γ) (h0 : 0 < t₀) (h1 : t₀ < 1)
    (hN : ∀ t ∈ Ioc 0 t₀, γ t ∈ N \ F) : OHtp F (slide e θ r γ t₀) :=
  by
  have hγm : ∀ t ∈ Ioc 0 t₀, t ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt h1⟩
  have hmx :
    ∀ q : ℝ × ℝ,
      q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → q.2 ≤ t₀ → max q.2 (q.1 * t₀) ∈ Ioc 0 t₀ :=
    fun q hq hq' => ⟨lt_max_of_lt_left hq.2.1, max_mem h0 hq.1 hq'⟩
  have hsec :
    ∀ q : ℝ × ℝ,
      q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 →
        q.2 ≤ t₀ → (1 - q.1) * r (γ q.2) + q.1 * (q.2 / t₀ * r (γ t₀)) ∈ Ioc (0 : ℝ) 1 :=
    fun q hq hq' =>
    comb_mem hq.1 (X.r_pos _ (hN _ ⟨hq.2.1, hq'⟩))
      (div_mem (X.r_pos _ (hN _ ⟨h0, le_rfl⟩)) hq.2.1 hq')
  refine ⟨?_, fun s hs t ht => ?_, fun O hO hF => ?_, fun O hO hF => ?_⟩
  · refine
      glue_on continuous_snd ?_ (hγ.cont.comp (by fun_prop) fun q hq => hq.1.2)
        fun q hq hq' => ?_
    · have c1 :
        ContinuousOn (fun q : ℝ × ℝ => θ (γ (max q.2 (q.1 * t₀))))
          (Icc 0 1 ×ˢ Ioo 0 1 ∩ {q | q.2 ≤ t₀}) :=
        X.θ_cont.comp (hγ.cont.comp (by fun_prop) fun q hq => hγm _ (hmx q hq.1 hq.2))
          fun q hq => sub_int (hN _ (hmx q hq.1 hq.2))
      have c2 :
        ContinuousOn (fun q : ℝ × ℝ => r (γ q.2)) (Icc 0 1 ×ˢ Ioo 0 1 ∩ {q | q.2 ≤ t₀}) :=
        X.r_cont.comp (hγ.cont.comp (by fun_prop) fun q hq => hq.1.2) fun q hq =>
          sub_int (hN _ ⟨hq.1.2.1, hq.2⟩)
      refine
        X.e_cont.comp
          (c1.prodMk
            (((continuousOn_const.sub continuousOn_fst).mul c2).add
              (continuousOn_fst.mul
                ((continuousOn_snd.div_const _).mul continuousOn_const))))
          fun q hq => ⟨trivial, Ioc_subset_Icc_self (hsec q hq.1 hq.2)⟩
    · have h2 : max t₀ (q.1 * t₀) = t₀ := max_eq_left (mul_le_of_le_one_left h0.le hq.1.2)
      rw [hq', h2, div_self h0.ne',
        show (1 - q.1) * r (γ t₀) + q.1 * (1 * r (γ t₀)) = r (γ t₀) by ring]
      exact X.right _ (sub_int (hN _ ⟨h0, le_rfl⟩))
  · unfold slide; split_ifs with h
    · exact (X.e_pos _ _ (hsec (s, t) ⟨hs, ht⟩ h)).2
    · exact hγ.avoid t ht
  · obtain ⟨δ, h2, h3⟩ := X.e_small O hO hF
    obtain ⟨δ', h4, h5⟩ := X.start hγ.const (half_pos h2)
    refine ⟨min (min δ' t₀) (t₀ * (δ / 2)), by positivity, fun s hs t ht hd => ?_⟩
    have h6 : t < t₀ := hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    unfold slide; rw [ite_eq_left h6.le]
    refine h3 _ _ (hsec (s, t) ⟨hs, ht⟩ h6.le) ?_
    have h7 := (h5 s hs t ht (hd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).2
    have h8 : t / t₀ < δ / 2 := by rw [div_lt_iff₀ h0, mul_comm]; exact hd.trans_le (min_le_right
        _ _)
    have h9 := X.r_pos _ (hN _ ⟨h0, le_rfl⟩)
    have h10 : t / t₀ * r (γ t₀) ≤ t / t₀ :=
      mul_le_of_le_one_right (div_nonneg ht.1.le h0.le) h9.2
    dsimp only at h7 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h7.le (sub_nonneg.2 hs.2),
      mul_le_mul_of_nonneg_left (h10.trans h8.le) hs.1]
  · obtain ⟨δ, h2, h3⟩ := hγ.tgt O hO hF
    refine ⟨min δ (1 - t₀), lt_min h2 (by linarith), fun s hs t ht hd => ?_⟩
    have h6 : ¬t ≤ t₀ := by have := hd.trans_le (min_le_right _ _); linarith
    unfold slide; rw [ite_eq_right h6]
    exact h3 t ht (hd.trans_le (min_le_left _ _))

/-- after the slide the path lands -/
lemma Collar.slide_land (hγ : ContinuousOn γ (Ioo 0 1)) (h0 : 0 < t₀) (_h1 : t₀ < 1)
    (hN : γ t₀ ∈ N \ F) :
    ContinuousOn (fun t => slide e θ r γ t₀ (1, t)) (Ico 0 1) ∧
      slide e θ r γ t₀ (1, 0) ∈ F :=
  by
  have e1 : ∀ t ≤ t₀, slide e θ r γ t₀ (1, t) = e (θ (γ t₀), t / t₀ * r (γ t₀)) :=
    fun t ht => by unfold slide; rw [ite_eq_left ht]; simp [max_eq_right ht]
  have hr := X.r_pos _ hN
  refine ⟨?_, by rw [e1 0 h0.le]; simpa using X.e_zero _⟩
  have h2 :=
    glue_on (A := Ico (0 : ℝ) 1) (k := id) (c := t₀) (f := fun t =>
      e (θ (γ t₀), t / t₀ * r (γ t₀))) (g := γ) continuous_id
      (X.e_cont.comp (by fun_prop) fun t ht => ⟨trivial, ?_⟩)
      (hγ.mono fun t ht => ⟨h0.trans_le ht.2, ht.1.2⟩) fun t _ ht => ?_
  · refine h2.congr fun t ht => ?_
    by_cases h : t ≤ t₀
    · rw [e1 t h]; exact (ite_eq_left h).symm
    · simp only [slide, id, ite_eq_right h]
  · have h3 : t / t₀ ≤ 1 := (div_le_one h0).2 ht.2
    have h4 : 0 ≤ t / t₀ := div_nonneg ht.1.1 h0.le
    exact ⟨mul_nonneg h4 hr.1.le, (mul_le_of_le_one_left hr.1.le h3).trans hr.2⟩
  · have ht : t = t₀ := ht
    rw [ht, div_self h0.ne', one_mul]; exact X.right _ (sub_int hN)

/-- the slide of a path that lands already is a homotopy of landed paths -/
lemma Collar.slide_landed (hγ : ContinuousOn γ (Ico 0 1)) (hγ0 : γ 0 ∈ F)
    (ha : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ F) (h0 : 0 < t₀) (h1 : t₀ < 1)
    (hN : ∀ t ∈ Ioc 0 t₀, γ t ∈ N \ F) :
    ContinuousOn (slide e θ r γ t₀) (Icc 0 1 ×ˢ Ico 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, slide e θ r γ t₀ (s, 0) ∈ F :=
  by
  have hN' : ∀ t ∈ Icc 0 t₀, γ t ∈ N \ interior F := fun t ht =>
    by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact X.land_mem hγ hγ0 ha
    · exact sub_int (hN t ⟨h, ht.2⟩)
  have hmx :
    ∀ q : ℝ × ℝ,
      q ∈ Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 → q.2 ≤ t₀ → max q.2 (q.1 * t₀) ∈ Icc 0 t₀ :=
    fun q hq hq' => ⟨le_max_of_le_left hq.2.1, max_mem h0 hq.1 hq'⟩
  constructor
  · refine
      glue_on continuous_snd ?_ (hγ.comp (by fun_prop) fun q hq => hq.1.2) fun q hq hq' =>
        ?_
    · have c1 :
        ContinuousOn (fun q : ℝ × ℝ => θ (γ (max q.2 (q.1 * t₀))))
          (Icc 0 1 ×ˢ Ico 0 1 ∩ {q | q.2 ≤ t₀}) :=
        X.θ_cont.comp
          (hγ.comp (by fun_prop) fun q hq =>
            ⟨(hmx q hq.1 hq.2).1, (hmx q hq.1 hq.2).2.trans_lt h1⟩)
          fun q hq => hN' _ (hmx q hq.1 hq.2)
      have c2 :
        ContinuousOn (fun q : ℝ × ℝ => r (γ q.2)) (Icc 0 1 ×ˢ Ico 0 1 ∩ {q | q.2 ≤ t₀}) :=
        X.r_cont.comp (hγ.comp (by fun_prop) fun q hq => hq.1.2) fun q hq =>
          hN' _ ⟨hq.1.2.1, hq.2⟩
      refine
        X.e_cont.comp
          (c1.prodMk
            (((continuousOn_const.sub continuousOn_fst).mul c2).add
              (continuousOn_fst.mul
                ((continuousOn_snd.div_const _).mul continuousOn_const))))
          fun q hq => ⟨trivial, ?_⟩
      obtain ⟨⟨hs, ht⟩, hq'⟩ := hq
      have a1 := X.r_mem (hN' _ ⟨ht.1, hq'⟩)
      have a2 := X.r_mem (hN' _ ⟨h0.le, le_rfl⟩)
      have a3 : q.2 / t₀ ≤ 1 := (div_le_one h0).2 hq'
      have a4 : 0 ≤ q.2 / t₀ := div_nonneg ht.1 h0.le
      have a5 : q.2 / t₀ * r (γ t₀) ≤ 1 := (mul_le_of_le_one_left a2.1 a3).trans a2.2
      have a6 : 0 ≤ q.2 / t₀ * r (γ t₀) := mul_nonneg a4 a2.1
      constructor
      · exact add_nonneg (mul_nonneg (by linarith [hs.2]) a1.1) (mul_nonneg hs.1 a6)
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 a1.2),
          mul_nonneg hs.1 (sub_nonneg.2 a5)]
    · have h2 : max t₀ (q.1 * t₀) = t₀ := max_eq_left (mul_le_of_le_one_left h0.le hq.1.2)
      rw [hq', h2, div_self h0.ne',
        show (1 - q.1) * r (γ t₀) + q.1 * (1 * r (γ t₀)) = r (γ t₀) by ring]
      exact X.right _ (hN' _ ⟨h0.le, le_rfl⟩)
  · intro s hs
    unfold slide; rw [ite_eq_left h0.le]
    have h2 := X.land_mem hγ hγ0 ha
    simp only [X.r_zero _ ⟨hγ0, h2.2⟩]
    simpa using X.e_zero _

/-- a family of paths slid at the same time -/
lemma Collar.slide_family {H : ℝ × ℝ → S} (hH : ContinuousOn H (Icc 0 1 ×ˢ Ioo 0 1))
    (h0 : 0 < t₀) (h1 : t₀ < 1) (hN : ∀ s ∈ Icc (0 : ℝ) 1, H (s, t₀) ∈ N \ F) :
    ContinuousOn (fun q : ℝ × ℝ => slide e θ r (fun t => H (q.1, t)) t₀ (1, q.2))
      (Icc 0 1 ×ˢ Ico 0 1) :=
  by
  have h2 :=
    glue_on (A := Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) (k := Prod.snd) (c := t₀) (f := fun q =>
      e (θ (H (q.1, t₀)), q.2 / t₀ * r (H (q.1, t₀)))) (g := H) continuous_snd ?_
      (hH.mono fun q hq => ⟨hq.1.1, h0.trans_le hq.2, hq.1.2.2⟩) fun q hq hq' => ?_
  · refine h2.congr fun q hq => ?_
    by_cases h : q.2 ≤ t₀
    · simp only [slide, ite_eq_left h]; simp [max_eq_right h]
    · simp only [slide, ite_eq_right h]
  · have hc :
      ContinuousOn (fun q : ℝ × ℝ => H (q.1, t₀)) (Icc 0 1 ×ˢ Ico 0 1 ∩ {q | q.2 ≤ t₀}) :=
      hH.comp (by fun_prop) fun q hq => ⟨hq.1.1, h0, h1⟩
    refine
      X.e_cont.comp
        ((X.θ_cont.comp hc fun q hq => sub_int (hN _ hq.1.1)).prodMk
          ((continuousOn_snd.div_const _).mul
            (X.r_cont.comp hc fun q hq => sub_int (hN _ hq.1.1))))
        fun q hq => ⟨trivial, ?_⟩
    have hr := X.r_pos _ (hN _ hq.1.1)
    have h3 : q.2 / t₀ ≤ 1 := (div_le_one h0).2 hq.2
    have h4 : 0 ≤ q.2 / t₀ := div_nonneg hq.1.2.1 h0.le
    exact ⟨mul_nonneg h4 hr.1.le, (mul_le_of_le_one_left hr.1.le h3).trans hr.2⟩
  · rw [hq', div_self h0.ne', one_mul]
    have : q = (q.1, t₀) := Prod.ext rfl hq'
    rw [this]; exact X.right _ (sub_int (hN _ hq.1))

omit X [TopologicalSpace S] [TopologicalSpace C] in
lemma slide_far (γ : ℝ → S) {s t : ℝ} (h : t₀ < t) : slide e θ r γ t₀ (s, t) = γ t := by
  unfold slide; rw [ite_eq_right (not_le.2 h)]

omit X in
/-- slide both ends -/
def slide2 (e : C × ℝ → S) (θ : S → C) (r : S → ℝ) (γ : ℝ → S) (t₀ t₁ : ℝ) (q : ℝ × ℝ) : S :=
  if q.2 ≤ 1 / 2 then slide e θ r γ t₀ q else slide e θ r (flip γ) t₁ (q.1, 1 - q.2)

variable {t₁ : ℝ}

omit X [TopologicalSpace S] [TopologicalSpace C] in
lemma slide2_mid (γ : ℝ → S) {s t : ℝ} (h : t₀ < t) (h' : t < 1 - t₁) :
    slide2 e θ r γ t₀ t₁ (s, t) = γ t :=
  by
  unfold slide2; dsimp only; split_ifs
  · exact slide_far γ h
  · rw [slide_far _ (by linarith)]; simp [flip]

omit X [TopologicalSpace S] [TopologicalSpace C] in
lemma slide2_zero (hN : ∀ t ∈ Ioc 0 t₀, e (θ (γ t), r (γ t)) = γ t)
    (hN' : ∀ t ∈ Ioc 0 t₁, e (θ (flip γ t), r (flip γ t)) = flip γ t) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : slide2 e θ r γ t₀ t₁ (0, t) = γ t :=
  by
  unfold slide2; dsimp only; split_ifs
  · exact slide_zero ht.1 hN
  · rw [slide_zero (io ht).1 hN']; simp [flip]

/-- where the two ends are close enough to the holes -/
structure Near (F N : Set S) (γ : ℝ → S) (t₀ t₁ : ℝ) : Prop where
  h0 : 0 < t₀
  h0' : t₀ < 1 / 2
  h1 : 0 < t₁
  h1' : t₁ < 1 / 2
  left : ∀ t ∈ Ioc 0 t₀, γ t ∈ N \ F
  right : ∀ t ∈ Ioc 0 t₁, flip γ t ∈ N \ F

omit X [TopologicalSpace S] [TopologicalSpace C] in
lemma half_eq (h : t₀ < 1 / 2) (h' : t₁ < 1 / 2) {q : ℝ × ℝ} (hq : q.2 = 1 / 2) :
    slide e θ r γ t₀ q = slide e θ r (flip γ) t₁ (q.1, 1 - q.2) :=
  by
  obtain ⟨s, t⟩ := q
  obtain rfl : t = 1 / 2 := hq
  rw [slide_far _ h, slide_far _ (by linarith)]; simp [flip]

lemma Collar.slide2_ohtp (hγ : OPath F γ) (h : Near F N γ t₀ t₁) :
    OHtp F (slide2 e θ r γ t₀ t₁) :=
  by
  obtain ⟨h0, h0', h1, h1', hN, hN'⟩ := h
  have a := X.slide_ohtp hγ h0 (by linarith) hN
  have b := (X.slide_ohtp hγ.flip h1 (by linarith) hN').flip
  refine
    ⟨glue_on continuous_snd (a.cont.mono inter_subset_left) (b.cont.mono inter_subset_left)
        fun q _ hq => half_eq h0' h1' hq,
      fun s hs t ht => ?_, fun O hO hF => ?_, fun O hO hF => ?_⟩
  · unfold slide2; dsimp only; split_ifs
    exacts [a.avoid s hs t ht, b.avoid s hs t ht]
  · obtain ⟨δ, h2, h3⟩ := a.src O hO hF
    obtain ⟨δ', h4, h5⟩ := b.src O hO hF
    refine ⟨min δ δ', lt_min h2 h4, fun s hs t ht hd => ?_⟩
    unfold slide2; dsimp only; split_ifs
    exacts [h3 s hs t ht (hd.trans_le (min_le_left _ _)),
      h5 s hs t ht (hd.trans_le (min_le_right _ _))]
  · obtain ⟨δ, h2, h3⟩ := a.tgt O hO hF
    obtain ⟨δ', h4, h5⟩ := b.tgt O hO hF
    refine ⟨min δ δ', lt_min h2 h4, fun s hs t ht hd => ?_⟩
    unfold slide2; dsimp only; split_ifs
    exacts [h3 s hs t ht (hd.trans_le (min_le_left _ _)),
      h5 s hs t ht (hd.trans_le (min_le_right _ _))]

omit X [TopologicalSpace S] in
/-- gluing two half-homotopies to one of landed paths -/
lemma glue_half [TopologicalSpace S] {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    {f g : Y × ℝ → S} (hf : ContinuousOn f (A ×ˢ Ico 0 1))
    (hg : ContinuousOn g (A ×ˢ Ico 0 1)) (he : ∀ y ∈ A, f (y, 1 / 2) = g (y, 1 / 2)) :
    ContinuousOn (fun q : Y × ℝ => if q.2 ≤ 1 / 2 then f q else g (q.1, 1 - q.2))
      (A ×ˢ Icc 0 1) :=
  by
  refine
    glue_on continuous_snd
      (hf.mono fun q hq => ⟨hq.1.1, hq.1.2.1, lt_of_le_of_lt hq.2 (by norm_num)⟩)
      (hg.comp (by fun_prop) fun q hq => ⟨hq.1.1, ?_, ?_⟩) fun q hq hq' => ?_
  · linarith [hq.1.2.2]
  · have : (1 / 2 : ℝ) ≤ q.2 := hq.2
    linarith
  · obtain ⟨y, t⟩ := q
    obtain rfl : t = 1 / 2 := hq'
    rw [he y hq.1]; norm_num

lemma Collar.slide2_land (hγ : ContinuousOn γ (Ioo 0 1)) (h : Near F N γ t₀ t₁) :
    ContinuousOn (fun t => slide2 e θ r γ t₀ t₁ (1, t)) (Icc 0 1) ∧
      slide2 e θ r γ t₀ t₁ (1, 0) ∈ F ∧ slide2 e θ r γ t₀ t₁ (1, 1) ∈ F :=
  by
  obtain ⟨h0, h0', h1, h1', hN, hN'⟩ := h
  have a := X.slide_land hγ h0 (by linarith) (hN _ ⟨h0, le_rfl⟩)
  have b :=
    X.slide_land (γ := flip γ) (hγ.comp (by fun_prop) fun t ht => io ht) h1 (by linarith)
      (hN' _ ⟨h1, le_rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · have :=
      glue_half (A := (univ : Set Unit)) (f := fun q => slide e θ r γ t₀ (1, q.2)) (g :=
        fun q => slide e θ r (flip γ) t₁ (1, q.2)) (a.1.comp (by fun_prop) fun q hq => hq.2)
        (b.1.comp (by fun_prop) fun q hq => hq.2) fun _ _ =>
        by
        have := half_eq (e := e) (θ := θ) (r := r) (γ := γ) h0' h1' (q := (1, 1 / 2)) rfl
        rw [this]; norm_num
    exact this.comp (f := fun t : ℝ => ((), t)) (by fun_prop) fun t ht => ⟨trivial, ht⟩
  · unfold slide2; rw [ite_eq_left (by norm_num)]; exact a.2
  · unfold slide2; rw [ite_eq_right (by norm_num)]; simpa using b.2

/-- sliding both ends of a landed path -/
lemma Collar.slide2_landed (hγ : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 ∈ F) (hγ1 : γ 1 ∈ F)
    (ha : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ F) (h : Near F N γ t₀ t₁) (ho : OPath F γ) :
    LHtp F (slide2 e θ r γ t₀ t₁) :=
  by
  have hav := (X.slide2_ohtp ho h).avoid
  obtain ⟨h0, h0', h1, h1', hN, hN'⟩ := h
  have a := X.slide_landed (hγ.mono Ico_subset_Icc_self) hγ0 ha h0 (by linarith) hN
  have b :=
    X.slide_landed (γ := flip γ)
      (hγ.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (by simpa [flip] using hγ1) (fun t ht => ha _ (io ht)) h1 (by linarith) hN'
  refine ⟨?_, hav, fun s hs => ?_, fun s hs => ?_⟩
  · refine glue_half a.1 b.1 fun s _ => ?_
    have := half_eq (e := e) (θ := θ) (r := r) (γ := γ) h0' h1' (q := (s, 1 / 2)) rfl
    rw [this]; norm_num
  · unfold slide2; rw [ite_eq_left (by norm_num)]; exact a.2 s hs
  · unfold slide2; rw [ite_eq_right (by norm_num)]; simpa using b.2 s hs

/-- sliding both ends of a family -/
lemma Collar.slide2_family {H : ℝ × ℝ → S} (hH : OHtp F H)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, Near F N (fun t => H (s, t)) t₀ t₁) :
    LHtp F fun q => slide2 e θ r (fun t => H (q.1, t)) t₀ t₁ (1, q.2) :=
  by
  obtain ⟨h0, h0', h1, h1', -, -⟩ := h 0 i0
  have a := X.slide_family hH.cont h0 (by linarith) fun s hs => (h s hs).left _ ⟨h0, le_rfl⟩
  have b :=
    X.slide_family hH.flip.cont h1 (by linarith) fun s hs => (h s hs).right _ ⟨h1, le_rfl⟩
  refine
    ⟨?_, fun s hs t ht => (X.slide2_ohtp (hH.slice hs) (h s hs)).avoid 1 i1 t ht,
      fun s hs => (X.slide2_land (hH.slice hs).cont (h s hs)).2.1, fun s hs =>
      (X.slide2_land (hH.slice hs).cont (h s hs)).2.2⟩
  refine
    glue_half (f := fun q : ℝ × ℝ => slide e θ r (fun t => H (q.1, t)) t₀ (1, q.2)) (g :=
      fun q : ℝ × ℝ => slide e θ r (flip fun t => H (q.1, t)) t₁ (1, q.2)) a b fun s _ => ?_
  have :=
    half_eq (e := e) (θ := θ) (r := r) (γ := fun t => H (s, t)) h0' h1' (q := (1, 1 / 2))
      rfl
  dsimp only; rw [this]; norm_num

lemma Collar.near {H : ℝ × ℝ → S} (h : OHtp F H) :
    ∃ t₀ t₁, ∀ s ∈ Icc (0 : ℝ) 1, Near F N (fun t => H (s, t)) t₀ t₁ :=
  by
  obtain ⟨δ, h1, h2⟩ := X.start h one_pos
  obtain ⟨δ', h1', h2'⟩ := X.start h.flip one_pos
  refine
    ⟨min (δ / 2) (1 / 4), min (δ' / 2) (1 / 4), fun s hs =>
      ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num), by positivity,
        (min_le_right _ _).trans_lt (by norm_num), fun t ht => ?_, fun t ht => ?_⟩⟩
  · have a := ht.2.trans (min_le_left _ _); have b := ht.2.trans (min_le_right _ _)
    exact (h2 s hs t ⟨ht.1, by linarith⟩ (by linarith)).1
  · have a := ht.2.trans (min_le_left _ _); have b := ht.2.trans (min_le_right _ _)
    exact (h2' s hs t ⟨ht.1, by linarith⟩ (by linarith)).1

/--
**Landing.** Every open path is homotopic to a proper path in the sense of `AmpFinal`; the
homotopy fixes the middle.
-/
theorem Collar.land (hγ : OPath F γ) :
    ∃ a : C(I, S),
      Proper F a ∧
        ∃ H,
          OHtp F H ∧
            (∀ t ∈ Ioo (0 : ℝ) 1, H (0, t) = γ t) ∧
              (∀ t ∈ Ioo (0 : ℝ) 1, H (1, t) = op a t) ∧ ∀ s, H (s, 1 / 2) = γ (1 / 2) :=
  by
  obtain ⟨t₀, t₁, h⟩ := X.near hγ.const
  have h := h 0 i0
  obtain ⟨a1, a2, a3⟩ := X.slide2_land hγ.cont h
  have a4 := X.slide2_ohtp hγ h
  exact
    ⟨pathOf _ a1, proper_pathOf a1 a2 a3 fun t ht => a4.avoid 1 i1 t ht, _, a4, fun t ht =>
      slide2_zero (fun t ht => X.right _ (sub_int (h.left t ht)))
        (fun t ht => X.right _ (sub_int (h.right t ht))) ht,
      fun t ht => (op_pathOf a1 ⟨ht.1.le, ht.2.le⟩).symm, fun s =>
      slide2_mid γ h.h0' (by linarith [h.h1'])⟩

/--
**Uniqueness of landing.** Two proper paths that are homotopic in the open surface are homotopic
in the sense of `AmpFinal`, in three steps whose middle points are controlled.
-/
theorem Collar.unique {a b : C(I, S)} (ha : Proper F a) (hb : Proper F b) {H : ℝ × ℝ → S}
    (hH : OHtp F H) (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, H (0, t) = op a t)
    (h1 : ∀ t ∈ Ioo (0 : ℝ) 1, H (1, t) = op b t) :
    ∃ K K₁ K₂,
      LHtp F K ∧
        LHtp F K₁ ∧
          LHtp F K₂ ∧
            (∀ t ∈ Icc (0 : ℝ) 1, K (0, t) = op a t) ∧
              (∀ s, K (s, 1 / 2) = op a (1 / 2)) ∧
                (∀ t ∈ Ioo (0 : ℝ) 1, K₁ (0, t) = K (1, t)) ∧
                  (∀ s ∈ Icc (0 : ℝ) 1, K₁ (s, 1 / 2) = H (s, 1 / 2)) ∧
                    (∀ t ∈ Ioo (0 : ℝ) 1, K₁ (1, t) = K₂ (1, t)) ∧
                      (∀ t ∈ Icc (0 : ℝ) 1, K₂ (0, t) = op b t) ∧
                        ∀ s, K₂ (s, 1 / 2) = op b (1 / 2) :=
  by
  obtain ⟨t₀, t₁, hn⟩ := X.near hH
  have key :
    ∀ (c : C(I, S)),
      Proper F c →
        ∀ s ∈ Icc (0 : ℝ) 1,
          (∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) = op c t) →
            Near F N (op c) t₀ t₁ ∧
              LHtp F (slide2 e θ r (op c) t₀ t₁) ∧
                (∀ t ∈ Icc (0 : ℝ) 1, slide2 e θ r (op c) t₀ t₁ (0, t) = op c t) ∧
                  ∀ t ∈ Ioo (0 : ℝ) 1,
                    slide2 e θ r (fun t => H (s, t)) t₀ t₁ (1, t) =
                      slide2 e θ r (op c) t₀ t₁ (1, t) :=
    by
    intro c hc s hs he
    obtain ⟨q0, q0', q1, q1', l, l'⟩ := hn s hs
    have hm : ∀ t ∈ Ioc 0 t₀, H (s, t) = op c t := fun t ht =>
      he t ⟨ht.1, by linarith [ht.2]⟩
    have hm' : ∀ t ∈ Ioc 0 t₁, flip (fun t => H (s, t)) t = flip (op c) t := fun t ht =>
      he _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have n : Near F N (op c) t₀ t₁ :=
      ⟨q0, q0', q1, q1', fun t ht => hm t ht ▸ l t ht, fun t ht => hm' t ht ▸ l' t ht⟩
    have hp := opath_op hc
    have L :=
      X.slide2_landed (op_cont c).continuousOn (by simpa using hc.1) (by simpa using hc.2.1)
        (fun t ht => proper_op hc ht) n hp
    have z : ∀ t ∈ Ioo (0 : ℝ) 1, slide2 e θ r (op c) t₀ t₁ (0, t) = op c t := fun t ht =>
      slide2_zero (fun t ht => X.right _ (sub_int (n.left t ht)))
        (fun t ht => X.right _ (sub_int (n.right t ht))) ht
    refine ⟨n, L, fun t ht => ?_, fun t ht => ?_⟩
    · have hc0 :=
        X.land_mem (γ := op c) (op_cont c).continuousOn (by simpa using hc.1) fun t ht =>
          proper_op hc ht
      have hc1 :=
        X.land_mem (γ := flip (op c))
          ((op_cont c).comp (by fun_prop : Continuous fun t : ℝ => 1 - t)).continuousOn
          (by simpa [flip] using hc.2.1) fun t ht => proper_op hc (io ht)
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]; unfold slide2 slide
        rw [ite_eq_left (by norm_num), ite_eq_left q0.le]
        simpa using X.right _ hc0
      rcases ht.2.eq_or_lt with h' | h'
      · rw [h']; unfold slide2 slide
        rw [ite_eq_right (by norm_num), ite_eq_left (by simpa using q1.le)]
        have := X.right _ hc1
        simpa [flip] using this
      · exact z t ⟨h, h'⟩
    · unfold slide2 slide
      dsimp only
      split_ifs with g1 g2 g2
      · have : max t (1 * t₀) ∈ Ioc 0 t₀ :=
          ⟨lt_max_of_lt_left ht.1, by rw [one_mul]; exact max_le g2 le_rfl⟩
        rw [hm _ this, hm t ⟨ht.1, g2⟩, hm t₀ ⟨q0, le_rfl⟩]
      · exact he t ht
      · have : max (1 - t) (1 * t₁) ∈ Ioc 0 t₁ :=
          ⟨lt_max_of_lt_left (io ht).1, by rw [one_mul]; exact max_le g2 le_rfl⟩
        rw [hm' _ this, hm' (1 - t) ⟨(io ht).1, g2⟩, hm' t₁ ⟨q1, le_rfl⟩]
      · exact he _ (io (io ht))
  obtain ⟨na, La, a0, a1⟩ := key a ha 0 i0 h0
  obtain ⟨nb, Lb, b0, b1⟩ := key b hb 1 i1 h1
  exact
    ⟨_, _, _, La, X.slide2_family hH hn, Lb, a0, fun s =>
      slide2_mid _ na.h0' (by linarith [na.h1']), a1, fun s hs =>
      slide2_mid _ na.h0' (by linarith [na.h1']), b1, b0, fun s =>
      slide2_mid _ nb.h0' (by linarith [nb.h1'])⟩

omit X in
/-- closed homotopies compose, even if the middle paths are only known to agree inside -/
lemma LHtp.join [T2Space S] {K K' : ℝ × ℝ → S} (h : LHtp F K) (h' : LHtp F K') {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : ∀ t ∈ Ioo (0 : ℝ) 1, K (s, t) = K' (s', t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, K (s, t) = K' (s', t) :=
  by
  have h1 : EqOn (fun t => K (s, t)) (fun t => K' (s', t)) (Icc 0 1) :=
    by
    refine
      EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1) (fun t ht => e t ht) (h.slice hs)
        (h'.slice hs') Ioo_subset_Icc_self ?_
    rw [closure_Ioo zero_ne_one]
  exact h1

/-- **Homotopy classes of proper paths and of open paths agree.** -/
theorem Collar.hom_of_ohom [T2Space S] {a b : C(I, S)} (ha : Proper F a) (hb : Proper F b)
    (h : OHom F (op a) (op b)) : Hom F a b :=
  by
  obtain ⟨H, h1, h2, h3⟩ := h
  obtain ⟨K, K₁, K₂, k, k1, k2, a1, -, a2, -, a3, a4, -⟩ := X.unique ha hb h1 h2 h3
  let c := pathOf _ (k.slice i1)
  let d := pathOf _ (k2.slice i1)
  have e1 : Hom F a c := k.hom a1 fun t ht => (op_pathOf (k.slice i1) ht).symm
  have e2 : Hom F c d :=
    k1.hom
      (fun t ht => (LHtp.join k1 k i0 i1 a2 t ht).trans (op_pathOf (k.slice i1) ht).symm)
      fun t ht => (LHtp.join k1 k2 i1 i1 a3 t ht).trans (op_pathOf (k2.slice i1) ht).symm
  exact (e1.trans e2).trans (k2.hom a4 fun t ht => (op_pathOf (k2.slice i1) ht).symm).symm

/-! ### Embedded and disjoint landings -/

/-- the last time in `(0, 1/2]` at which the path is in the thin collar `r ≤ ε` -/
lemma Collar.last [T2Space S] (hγ : OPath F γ) :
    ∃ ε₀ > 0,
      ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        ∃ t₀ > 0,
          t₀ < 1 / 2 ∧
            (∀ t ∈ Ioc 0 t₀, γ t ∈ N \ F) ∧
              r (γ t₀) = ε ∧ ∀ t ∈ Ioc t₀ (1 / 2), ¬(γ t ∈ N ∧ r (γ t) ≤ ε) :=
  by
  obtain ⟨δ, h1, h2⟩ := X.start hγ.const one_pos
  set τ := min (δ / 2) (1 / 4) with hτ
  have t1 : 0 < τ := by positivity
  have t2 : τ ≤ 1 / 4 := min_le_right _ _
  have t3 : τ ≤ δ / 2 := min_le_left _ _
  have hN : ∀ t ∈ Ioc 0 τ, γ t ∈ N \ F := fun t ht =>
    (h2 0 i0 t ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2])).1
  have hsub : Icc τ (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨t1.trans_le ht.1, by linarith [ht.2]⟩
  have hC : IsCompact (γ '' Icc τ (1 / 2)) :=
    isCompact_Icc.image_of_continuousOn (hγ.cont.mono hsub)
  obtain ⟨ε₁, h3, h4⟩ :=
    X.e_small (γ '' Icc τ (1 / 2))ᶜ hC.isClosed.isOpen_compl fun x hx => by
      rintro ⟨t, ht, rfl⟩; exact hγ.avoid t (hsub ht) hx
  have far : ∀ t ∈ Icc τ (1 / 2), γ t ∈ N → ε₁ ≤ r (γ t) := fun t ht hx =>
    by
    by_contra! h
    have hx' : γ t ∈ N \ F := ⟨hx, hγ.avoid t (hsub ht)⟩
    have h5 := h4 (θ (γ t)) (r (γ t)) (X.r_pos _ hx') h
    rw [X.right _ (sub_int hx')] at h5
    exact h5 ⟨t, ht, rfl⟩
  refine ⟨ε₁, h3, fun ε hε => ?_⟩
  obtain ⟨δ', h5, h6⟩ := X.start hγ.const hε.1
  set ν := min (δ' / 2) τ
  have s1 : 0 < ν := by positivity
  have s2 : ν ≤ τ := min_le_right _ _
  have s3 : ν ≤ δ' / 2 := min_le_left _ _
  have hcr : ContinuousOn (fun t => r (γ t)) (Icc ν τ) :=
    X.r_cont.comp (hγ.cont.mono fun t ht => ⟨s1.trans_le ht.1, by linarith [ht.2]⟩)
      fun t ht => sub_int (hN t ⟨s1.trans_le ht.1, ht.2⟩)
  have hA : IsCompact (Icc ν τ ∩ (fun t => r (γ t)) ⁻¹' Iic ε) :=
    isCompact_Icc.of_isClosed_subset
      (hcr.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t₀, ⟨k1, k2⟩, k3⟩ :=
    hA.exists_isGreatest ⟨ν, ⟨le_rfl, s2⟩, (h6 0 i0 ν ⟨s1, by linarith⟩ (by linarith)).2.le⟩
  have k4 : r (γ t₀) ≤ ε := k2
  have k5 : ε < r (γ τ) := hε.2.trans_le (far τ ⟨le_rfl, by linarith⟩ (hN τ ⟨t1, le_rfl⟩).1)
  have k6 : r (γ t₀) = ε :=
    by
    obtain ⟨t, ht, h⟩ :=
      intermediate_value_Icc k1.2 (hcr.mono (Icc_subset_Icc k1.1 le_rfl)) ⟨k4, k5.le⟩
    have h7 : t ≤ t₀ := k3 ⟨⟨k1.1.trans ht.1, ht.2⟩, h.le⟩
    rw [← le_antisymm h7 ht.1]; exact h
  refine
    ⟨t₀, s1.trans_le k1.1, by linarith [k1.2], fun t ht => hN t ⟨ht.1, ht.2.trans k1.2⟩, k6,
      fun t ht h => ?_⟩
  rcases le_or_gt t τ with h7 | h7
  · exact absurd (k3 ⟨⟨k1.1.trans ht.1.le, h7⟩, h.2⟩) (not_le.2 ht.1)
  · exact absurd (hε.2.trans_le (far t ⟨h7.le, ht.2⟩ h.1)) (not_lt.2 h.2)

omit X in
/-- `a` is the landing of `γ` along the circles `r = ε` -/
structure Good (F N : Set S) (e : C × ℝ → S) (θ : S → C) (r : S → ℝ) (γ : ℝ → S) (ε : ℝ)
    (a : C(I, S)) (t₀ t₁ : ℝ) : Prop where
  h0 : 0 < t₀
  h0' : t₀ < 1 / 2
  h1 : 0 < t₁
  h1' : t₁ < 1 / 2
  r0 : γ t₀ ∈ N \ F ∧ r (γ t₀) = ε
  r1 : γ (1 - t₁) ∈ N \ F ∧ r (γ (1 - t₁)) = ε
  mid : ∀ t : I, t₀ < t → (t : ℝ) < 1 - t₁ → a t = γ t ∧ ¬(γ t ∈ N ∧ r (γ t) ≤ ε)
  ini : ∀ t : I, (t : ℝ) ≤ t₀ → a t = e (θ (γ t₀), t / t₀ * ε)
  fin : ∀ t : I, 1 - t₁ ≤ t → a t = e (θ (γ (1 - t₁)), (1 - t) / t₁ * ε)

theorem Collar.land_good [T2Space S] (hγ : OPath F γ) :
    ∃ ε₀ > 0,
      ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        ∃ a : C(I, S), Proper F a ∧ OHom F γ (op a) ∧ ∃ t₀ t₁, Good F N e θ r γ ε a t₀ t₁ :=
  by
  obtain ⟨ε₀, h1, h2⟩ := X.last hγ
  obtain ⟨ε₁, h3, h4⟩ := X.last hγ.flip
  refine ⟨min ε₀ ε₁, lt_min h1 h3, fun ε hε => ?_⟩
  obtain ⟨t₀, a1, a2, a3, a4, a5⟩ := h2 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨t₁, b1, b2, b3, b4, b5⟩ := h4 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  have h : Near F N γ t₀ t₁ := ⟨a1, a2, b1, b2, a3, b3⟩
  obtain ⟨c1, c2, c3⟩ := X.slide2_land hγ.cont h
  have c4 := X.slide2_ohtp hγ h
  refine
    ⟨pathOf _ c1, proper_pathOf c1 c2 c3 fun t ht => c4.avoid 1 i1 t ht,
      ⟨_, c4, fun t ht =>
        slide2_zero (fun t ht => X.right _ (sub_int (h.left t ht)))
          (fun t ht => X.right _ (sub_int (h.right t ht))) ht,
        fun t ht => (op_pathOf c1 ⟨ht.1.le, ht.2.le⟩).symm⟩,
      t₀, t₁, a1, a2, b1, b2, ⟨a3 _ ⟨a1, le_rfl⟩, a4⟩, ⟨b3 _ ⟨b1, le_rfl⟩, b4⟩,
      fun t ht ht' => ⟨slide2_mid γ ht ht', ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_or_gt (t : ℝ) (1 / 2) with h5 | h5
    · exact a5 t ⟨ht, h5⟩
    · have := b5 (1 - t) ⟨by linarith, by linarith⟩
      simpa [flip] using this
  · change slide2 e θ r γ t₀ t₁ (1, (t : ℝ)) = _
    unfold slide2 slide; dsimp only
    rw [ite_eq_left (by linarith), ite_eq_left ht]; simp [max_eq_right ht, a4]
  · change slide2 e θ r γ t₀ t₁ (1, (t : ℝ)) = _
    unfold slide2 slide; dsimp only
    have h5 : 1 - (t : ℝ) ≤ t₁ := by linarith
    rw [ite_eq_right (by linarith), ite_eq_left h5]
    have h6 : flip γ t₁ = γ (1 - t₁) := rfl
    have b4' : r (γ (1 - t₁)) = ε := b4
    simp [max_eq_right h5, h6, b4']

/-- the three parts of a good landing -/
lemma Good.cases {a : C(I, S)} {ε : ℝ} (hε : 0 < ε)
    (h : Good F N e θ r γ ε a t₀ t₁) (t : I) :
    (a t = γ t ∧ (t : ℝ) ∈ Ioo t₀ (1 - t₁) ∧ ¬(γ t ∈ N ∧ r (γ t) ≤ ε)) ∨
      ∃ c ρ,
        a t = e (c, ρ) ∧
          ρ ∈ Icc 0 ε ∧
            (((t : ℝ) ≤ t₀ ∧ e (c, ε) = γ t₀ ∧ ρ = t / t₀ * ε) ∨
              (1 - t₁ ≤ t ∧ e (c, ε) = γ (1 - t₁) ∧ ρ = (1 - t) / t₁ * ε)) :=
  by
  have q : ∀ u v : ℝ, 0 ≤ u → u ≤ v → 0 < v → u / v * ε ∈ Icc 0 ε := fun u v hu huv hv =>
    ⟨mul_nonneg (div_nonneg hu hv.le) hε.le,
      mul_le_of_le_one_left hε.le ((div_le_one hv).2 huv)⟩
  rcases le_or_gt (t : ℝ) t₀ with h1 | h1
  · refine Or.inr ⟨_, _, h.ini t h1, q _ _ t.property.1 h1 h.h0, Or.inl ⟨h1, ?_, rfl⟩⟩
    have := X.right _ (sub_int h.r0.1); rwa [h.r0.2] at this
  rcases le_or_gt (1 - t₁) (t : ℝ) with h2 | h2
  · refine
      Or.inr
        ⟨_, _, h.fin t h2, q _ _ (by linarith [t.property.2]) (by linarith) h.h1,
          Or.inr ⟨h2, ?_, rfl⟩⟩
    have := X.right _ (sub_int h.r1.1); rwa [h.r1.2] at this
  · exact Or.inl ⟨(h.mid t h1 h2).1, ⟨h1, h2⟩, (h.mid t h1 h2).2⟩

lemma Collar.e_in {c : C} {ρ ε : ℝ} (hρ : ρ ∈ Icc 0 ε) (hε1 : ε ≤ 1) :
    e (c, ρ) ∈ F ∨ (e (c, ρ) ∈ N ∧ r (e (c, ρ)) ≤ ε) :=
  by
  rcases hρ.1.eq_or_lt with h | h
  · rw [← h]; exact Or.inl (X.e_zero c)
  · exact
      Or.inr ⟨(X.e_pos c ρ ⟨h, hρ.2.trans hε1⟩).1, by
        rw [(X.left c ρ ⟨h.le, hρ.2.trans hε1⟩).2]
        exact hρ.2⟩

/-- a good landing of an embedded path is embedded -/
theorem Good.inj {a : C(I, S)} {ε : ℝ} (hγ : OPath F γ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (h : Good F N e θ r γ ε a t₀ t₁) (hi : InjOn γ (Ioo 0 1)) :
    Function.Injective a :=
  by
  have hI : ∀ t : ℝ, t ∈ Ioo t₀ (1 - t₁) → t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨h.h0.trans ht.1, by linarith [ht.2, h.h1]⟩
  have hx :
    ∀ {c c' : C} {ρ ρ' : ℝ},
      ρ ∈ Icc 0 ε → ρ' ∈ Icc 0 ε → e (c, ρ) = e (c', ρ') → c = c' ∧ ρ = ρ' :=
    fun {c c' ρ ρ'} h1 h2 h3 =>
    by
    have l1 := X.left c ρ ⟨h1.1, h1.2.trans hε1⟩
    have l2 := X.left c' ρ' ⟨h2.1, h2.2.trans hε1⟩
    exact ⟨l1.1.symm.trans (h3 ▸ l2.1), l1.2.symm.trans (h3 ▸ l2.2)⟩
  have hn :
    ∀ t : I,
      (t : ℝ) ∈ Ioo t₀ (1 - t₁) →
        ¬(γ t ∈ N ∧ r (γ t) ≤ ε) → ∀ c, ∀ ρ ∈ Icc 0 ε, γ t ≠ e (c, ρ) :=
    fun t ht h1 c ρ hρ h2 =>
    by
    rcases X.e_in (c := c) hρ hε1 with h3 | h3
    · exact hγ.avoid t (hI t ht) (h2 ▸ h3)
    · exact h1 (h2 ▸ h3)
  have h01 : γ t₀ ≠ γ (1 - t₁) := fun h' =>
    by
    have := hi ⟨h.h0, by linarith [h.h0']⟩ ⟨by linarith [h.h1'], by linarith [h.h1]⟩ h'
    linarith [h.h0', h.h1']
  have sol : ∀ {u v w : ℝ}, 0 < w → u / w * ε = v / w * ε → u = v := fun hw h =>
    by
    have := mul_right_cancel₀ hε.ne' h
    exact (div_left_inj₀ hw.ne').1 this
  intro s t hst
  rcases h.cases X hε s with ⟨a1, a2, a3⟩ | ⟨c, ρ, a1, a2, a3⟩ <;>
    rcases h.cases X hε t with ⟨b1, b2, b3⟩ | ⟨c', ρ', b1, b2, b3⟩
  · exact Subtype.ext (hi (hI _ a2) (hI _ b2) (by rw [← a1, ← b1, hst]))
  · exact (hn s a2 a3 c' ρ' b2 (by rw [← a1, ← b1, hst])).elim
  · exact (hn t b2 b3 c ρ a2 (by rw [← a1, ← b1, hst])).elim
  · obtain ⟨rfl, rfl⟩ := hx a2 b2 (by rw [← a1, ← b1, hst])
    rcases a3 with ⟨-, a4, a5⟩ | ⟨-, a4, a5⟩ <;> rcases b3 with ⟨-, b4, b5⟩ | ⟨-, b4, b5⟩
    · exact Subtype.ext (sol h.h0 (a5.symm.trans b5))
    · exact (h01 (a4.symm.trans b4)).elim
    · exact (h01 (b4.symm.trans a4)).elim
    · have := sol h.h1 (a5.symm.trans b5)
      exact Subtype.ext (by linarith)

/-- good landings of disjoint paths, along the same circles, are disjoint -/
theorem Good.disj {a b : C(I, S)} {ε : ℝ} {δ : ℝ → S} {u₀ u₁ : ℝ}
    (hγ : OPath F γ) (hδ : OPath F δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : Good F N e θ r γ ε a t₀ t₁) (h' : Good F N e θ r δ ε b u₀ u₁)
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, γ s ≠ δ t) :
    Disjoint (range a) (range b) :=
  by
  have hn : ∀ x : S, x ∉ F → ¬(x ∈ N ∧ r x ≤ ε) → ∀ c, ∀ ρ ∈ Icc 0 ε, x ≠ e (c, ρ) :=
    fun x hx h1 c ρ hρ h2 =>
    by
    rcases X.e_in (c := c) hρ hε1 with h3 | h3
    · exact hx (h2 ▸ h3)
    · exact h1 (h2 ▸ h3)
  have q0 : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨h.h0, by linarith [h.h0']⟩
  have q1 : 1 - t₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h.h1'], by linarith [h.h1]⟩
  have q0' : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨h'.h0, by linarith [h'.h0']⟩
  have q1' : 1 - u₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h'.h1'], by linarith [h'.h1]⟩
  have hI : ∀ t : ℝ, t ∈ Ioo t₀ (1 - t₁) → t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨q0.1.trans ht.1, ht.2.trans q1.2⟩
  have hI' : ∀ t : ℝ, t ∈ Ioo u₀ (1 - u₁) → t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨q0'.1.trans ht.1, ht.2.trans q1'.2⟩
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, hst⟩
  rcases h.cases X hε s with ⟨a1, a2, a3⟩ | ⟨c, ρ, a1, a2, a3⟩ <;>
    rcases h'.cases X hε t with ⟨b1, b2, b3⟩ | ⟨c', ρ', b1, b2, b3⟩
  · exact hd _ (hI _ a2) _ (hI' _ b2) (by rw [← a1, ← b1, hst])
  · exact hn _ (hγ.avoid _ (hI _ a2)) a3 c' ρ' b2 (by rw [← a1, ← b1, hst])
  · exact hn _ (hδ.avoid _ (hI' _ b2)) b3 c ρ a2 (by rw [← a1, ← b1, hst])
  · have h3 : e (c, ρ) = e (c', ρ') := by rw [← a1, ← b1, hst]
    have h4 : c = c' := by
      have l1 := X.left c ρ ⟨a2.1, a2.2.trans hε1⟩
      have l2 := X.left c' ρ' ⟨b2.1, b2.2.trans hε1⟩
      exact l1.1.symm.trans (h3 ▸ l2.1)
    subst h4
    rcases a3 with ⟨-, a4, -⟩ | ⟨-, a4, -⟩ <;> rcases b3 with ⟨-, b4, -⟩ | ⟨-, b4, -⟩
    exacts [hd _ q0 _ q0' (a4.symm.trans b4), hd _ q0 _ q1' (a4.symm.trans b4),
      hd _ q1 _ q0' (a4.symm.trans b4), hd _ q1 _ q1' (a4.symm.trans b4)]

end Coll
end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval Metric

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp)

/-! ## 3. Collars of disjoint closed disks -/

/-- `D i` are pairwise disjoint closed disks, with charts of the whole plane. -/
structure Disks {ι : Type} (D : ι → Set ℂ) (g : ι → ℂ ≃ₜ ℂ) : Prop where
  im : ∀ i, g i '' closedBall 0 1 = D i
  disj : ∀ i j, i ≠ j → Disjoint (D i) (D j)

/-- the direction of a point -/
def dirn (w : ℂ) : sphere (0 : ℂ) 1 := ⟨if w = 0 then 1 else w / ‖w‖, by
  split_ifs with h
  · simp
  · simp [norm_ne_zero_iff.2 h]⟩

lemma dirn_cont : ContinuousOn dirn {0}ᶜ :=
  by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  have : ContinuousOn (fun w : ℂ => w / ‖w‖) {0}ᶜ :=
    continuousOn_id.div (by fun_prop) fun w hw => by simpa using hw
  exact this.congr fun w hw => ite_eq_right hw

lemma dirn_mul {w : ℂ} (hw : w ≠ 0) : ((‖w‖ : ℝ) : ℂ) * (dirn w : ℂ) = w := by
  have : (dirn w : ℂ) = w / ‖w‖ := ite_eq_right hw
  have h : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  rw [this, mul_div_cancel₀ _ h]

lemma dirn_of (u : sphere (0 : ℂ) 1) {t : ℝ} (ht : 0 < t) : dirn ((t : ℂ) * u) = u :=
  by
  have hu : ‖(u : ℂ)‖ = 1 := by simp
  have h0 : (t : ℂ) * u ≠ 0 :=
    mul_ne_zero (by exact_mod_cast ht.ne')
      (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero))
  apply Subtype.ext
  have : (dirn ((t : ℂ) * u) : ℂ) = (t : ℂ) * u / ‖(t : ℂ) * u‖ := ite_eq_right h0
  rw [this, norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_one]
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

namespace Disks
variable {ι : Type} {D : ι → Set ℂ} {g : ι → ℂ ≃ₜ ℂ} (Δ : Disks D g)
include Δ

lemma compact (i : ι) : IsCompact (D i) :=
  Δ.im i ▸ (isCompact_closedBall _ _).image (g i).continuous

lemma mem_iff {i : ι} {x : ℂ} : x ∈ D i ↔ ‖(g i).symm x‖ ≤ 1 := by
  rw [← Δ.im i, (g i).image_eq_preimage_symm]; simp

/-- thin closed neighborhoods of a disk -/
lemma thin (i : ι) {O : Set ℂ} (hO : IsOpen O) (h : D i ⊆ O) :
    ∃ δ > 0, ∀ x, ‖(g i).symm x‖ ≤ 1 + δ → x ∈ O :=
  by
  have h1 : closedBall (0 : ℂ) 1 ⊆ g i ⁻¹' O := fun w hw =>
    h (Δ.im i ▸ mem_image_of_mem _ hw)
  obtain ⟨δ, h2, h3⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
      (hO.preimage (g i).continuous) h1
  refine ⟨δ, h2, fun x hx => ?_⟩
  rw [cthickening_closedBall h2.le zero_le_one] at h3
  have :=
    h3
      (show (g i).symm x ∈ closedBall 0 (δ + 1) by
        simp only [mem_closedBall, dist_zero_right]; linarith)
  simpa using this

lemma thin_all [Finite ι] {O : Set ℂ} (hO : IsOpen O) (h : (⋃ i, D i) ⊆ O) :
    ∃ δ > 0, ∀ i x, ‖(g i).symm x‖ ≤ 1 + δ → x ∈ O :=
  by
  choose δ h1 h2 using fun i => Δ.thin i hO ((subset_iUnion D i).trans h)
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  obtain ⟨i₀, h3⟩ := Finite.exists_min δ
  exact ⟨δ i₀, h1 i₀, fun i x hx => h2 i x (hx.trans (by linarith [h3 i]))⟩

/-- disjoint thin closed neighborhoods -/
lemma width [Finite ι] :
    ∃ ρ > 0, ∀ i j x, ‖(g i).symm x‖ ≤ 1 + ρ → ‖(g j).symm x‖ ≤ 1 + ρ → i = j :=
  by
  classical
  have h :
    ∀ q : ι × ι,
      ∃ ρ > 0, ∀ x, ‖(g q.1).symm x‖ ≤ 1 + ρ → ‖(g q.2).symm x‖ ≤ 1 + ρ → q.1 = q.2 :=
    by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun _ _ _ => hij⟩
    obtain ⟨O, O', h1, h2, h3, h4, h5⟩ :=
      SeparatedNhds.of_isCompact_isCompact (Δ.compact i) (Δ.compact j) (Δ.disj i j hij)
    obtain ⟨δ, a1, a2⟩ := Δ.thin i h1 h3
    obtain ⟨δ', b1, b2⟩ := Δ.thin j h2 h4
    exact
      ⟨min δ δ', lt_min a1 b1, fun x hx hx' =>
        (Set.disjoint_left.1 h5 (a2 x (hx.trans (by linarith [min_le_left δ δ'])))
            (b2 x (hx'.trans (by linarith [min_le_right δ δ'])))).elim⟩
  choose ρ h1 h2 using h
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  obtain ⟨q₀, h3⟩ := Finite.exists_min ρ
  exact
    ⟨ρ q₀, h1 q₀, fun i j x hx hx' =>
      h2 (i, j) x (hx.trans (by linarith [h3 (i, j)]))
        (hx'.trans (by linarith [h3 (i, j)]))⟩

/-- **The union of finitely many disjoint closed disks has a collar.** -/
theorem collar [Finite ι] [Nonempty ι] : ∃ (C : Type) (_ : TopologicalSpace C) (N : Set ℂ)
    (e : C × ℝ → ℂ) (θ : ℂ → C) (r : ℂ → ℝ), Collar (⋃ i, D i) N e θ r := by
  classical
  obtain ⟨ρ, hρ, hsep⟩ := Δ.width
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let M : ι → Set ℂ := fun i => {x | ‖(g i).symm x‖ ≤ 1 + ρ}
  have hMc : ∀ i, IsClosed (M i) := fun i => isClosed_le (by fun_prop) continuous_const
  let idx : ℂ → ι := fun x => if h : ∃ i, x ∈ M i then h.choose else Classical.arbitrary ι
  have hidx : ∀ {i x}, x ∈ M i → idx x = i := fun {i x} h => by
    have h' : ∃ i, x ∈ M i := ⟨i, h⟩
    simp only [idx, dite_eq_left h']; exact hsep _ _ x h'.choose_spec h
  let w : ℂ → ℂ := fun x => (g (idx x)).symm x
  have hw : ∀ {i x}, x ∈ M i → w x = (g i).symm x := fun h => by simp only [w, hidx h]
  let N : Set ℂ := ⋃ i, M i
  have hDM : ∀ i, D i ⊆ M i := fun i x hx => (Δ.mem_iff.1 hx).trans (by linarith)
  have hloc : ∀ i, ∀ x ∈ M i, ∀ᶠ y in 𝓝[N] x, y ∈ M i := fun i x hx => by
    have h1 : IsClosed (⋃ j ∈ {j | j ≠ i}, M j) := (toFinite {j | j ≠ i}).isClosed_biUnion fun j _
        => hMc j
    have h2 : x ∉ ⋃ j ∈ {j | j ≠ i}, M j := fun h => by
      obtain ⟨j, hj, h3⟩ := mem_iUnion₂.1 h; exact hj (hsep j i x h3 hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.isOpen_compl.mem_nhds h2), self_mem_nhdsWithin]
        with y hy hyN
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyN
    by_cases h : j = i
    · exact h ▸ hj
    · exact (hy (mem_iUnion₂.2 ⟨j, h, hj⟩)).elim
  have hwc : ContinuousOn w N := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ((g i).symm.continuous.continuousWithinAt (s := N)).congr_of_eventuallyEq ((hloc i x
        hi).mono fun y hy => hw hy) (hw hi)
  have hic : ContinuousOn idx N := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (continuousWithinAt_const (b := i)).congr_of_eventuallyEq ((hloc i x hi).mono fun y hy
        => hidx hy) (hidx hi)
  have hint : ∀ x ∈ N \ interior (⋃ i, D i), 1 ≤ ‖w x‖ := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
    by_contra! h
    rw [hw hi] at h
    refine hx.2 (mem_interior.2 ⟨(g i).symm ⁻¹' ball 0 1, fun y hy => mem_iUnion.2 ⟨i,
        Δ.mem_iff.2 (by simpa using (le_of_lt (mem_ball_zero_iff.1 hy)))⟩,
      isOpen_ball.preimage (g i).symm.continuous, by simpa using h⟩)
  have hF : ∀ {i x}, x ∈ M i → (x ∈ ⋃ i, D i) → ‖(g i).symm x‖ ≤ 1 := fun {i x} h h' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h'
    obtain rfl := hsep i j x h (hDM j hj)
    exact Δ.mem_iff.1 hj
  -- the product structure
  let e : (ι × sphere (0 : ℂ) 1) × ℝ → ℂ := fun q => g q.1.1 (((1 + ρ * q.2 : ℝ) : ℂ) * q.1.2)
  have hu : ∀ u : sphere (0 : ℂ) 1, ‖(u : ℂ)‖ = 1 := fun u => by simp
  have hen : ∀ i u, ∀ t ≥ (0 : ℝ), ‖(g i).symm (e ((i, u), t))‖ = 1 + ρ * t := fun i u t ht => by
    simp only [e, Homeomorph.symm_apply_apply, norm_mul, hu, mul_one, Complex.norm_real]
    exact Real.norm_of_nonneg (by positivity)
  have heM : ∀ i u, ∀ t ∈ Icc (0 : ℝ) 1, e ((i, u), t) ∈ M i := fun i u t ht => by
    change ‖_‖ ≤ _; rw [hen i u t ht.1]; nlinarith [ht.2]
  have hec : Continuous e := by
    have : Continuous fun q : ι × ((sphere (0 : ℂ) 1) × ℝ) => g q.1 (((1 + ρ * q.2.2 : ℝ) : ℂ)
        * q.2.1) :=
      continuous_prod_of_discrete_left.2 fun i => (g i).continuous.comp (by fun_prop)
    exact this.comp (f := fun q : (ι × sphere (0 : ℂ) 1) × ℝ => (q.1.1, (q.1.2, q.2))) (by fun_prop)
  refine ⟨ι × sphere (0 : ℂ) 1, inferInstance, N, e, fun x => (idx x, dirn (w x)),
      fun x => (‖w x‖ - 1) / ρ, hec.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, u⟩
    exact mem_iUnion.2 ⟨i, Δ.mem_iff.2 (by rw [hen i u 0 le_rfl]; simp)⟩
  · rintro ⟨i, u⟩ t ht
    have h1 := heM i u t ⟨ht.1.le, ht.2⟩
    refine ⟨mem_iUnion.2 ⟨i, h1⟩, fun h => ?_⟩
    have := hF h1 h
    rw [hen i u t ht.1.le] at this
    nlinarith [mul_pos hρ ht.1]
  · intro O hO hFO
    obtain ⟨δ, h1, h2⟩ := Δ.thin_all hO hFO
    refine ⟨δ / ρ, div_pos h1 hρ, ?_⟩
    rintro ⟨i, u⟩ t ht hd
    refine h2 i _ ?_
    rw [hen i u t ht.1.le]
    rw [lt_div_iff₀ hρ] at hd; linarith
  · exact (hic.mono sdiff_subset).prodMk (dirn_cont.comp (hwc.mono sdiff_subset) fun x hx h => by
      have := hint x hx; rw [mem_singleton_iff.1 h] at this; norm_num at this)
  · exact ((hwc.mono sdiff_subset).norm.sub continuousOn_const).div_const _
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
    have h1 := hint x ⟨mem_iUnion.2 ⟨i, hDM i hi⟩, hx.2⟩
    have h2 := Δ.mem_iff.1 hi
    rw [← hw (hDM i hi)] at h2
    simp [le_antisymm h2 h1]
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
    have h1 : 1 < ‖w x‖ := by
      by_contra! h
      rw [hw hi] at h
      exact hx.2 (mem_iUnion.2 ⟨i, Δ.mem_iff.2 h⟩)
    have h2 : ‖w x‖ ≤ 1 + ρ := by rw [hw hi]; exact hi
    exact ⟨div_pos (by linarith) hρ, (div_le_one hρ).2 (by linarith)⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
    have h1 := hint x hx
    have h0 : w x ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
    simp only [e]
    rw [show 1 + ρ * ((‖w x‖ - 1) / ρ) = ‖w x‖ by field_simp; ring, dirn_mul h0]
    simp [w]
  · rintro ⟨i, u⟩ t ht
    have h1 := heM i u t ht
    have h2 : w (e ((i, u), t)) = ((1 + ρ * t : ℝ) : ℂ) * u := by rw [hw h1]; simp [e]
    have h3 : 0 < 1 + ρ * t := by nlinarith [mul_nonneg hρ.le ht.1]
    refine ⟨Prod.ext (hidx h1) ?_, ?_⟩
    · simp only [h2]; exact dirn_of u h3
    · rw [h2, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg h3.le]; field_simp; ring
  · rintro x ⟨hx, -⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, hDM i hi⟩
  · intro δ hδ
    refine ⟨⋃ i, (g i).symm ⁻¹' ball 0 (1 + ρ * min δ 1), isOpen_iUnion fun i =>
        isOpen_ball.preimage (g i).symm.continuous, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have : 0 < ρ * min δ 1 := by positivity
      exact mem_iUnion.2 ⟨i, by simpa using (Δ.mem_iff.1 hi).trans_lt (by linarith)⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
      have hi : ‖(g i).symm x‖ < 1 + ρ * min δ 1 := by simpa using hi
      have h1 : x ∈ M i := hi.le.trans (by nlinarith [min_le_right δ 1])
      refine ⟨mem_iUnion.2 ⟨i, h1⟩, ?_⟩
      rw [hw h1, div_lt_iff₀ hρ]; nlinarith [min_le_left δ 1]

end Disks

/-! ## 4. Lifting to coverings -/

/--
Extension of a lift to boundary points, for a closed map with finite fibers: the cluster set at a
boundary point is connected and lies in a fiber.
-/
lemma ext_lift {P E X : Type*} [TopologicalSpace P] [TopologicalSpace E] [T2Space E]
    [RegularSpace E] [TopologicalSpace X] [T2Space X] {G : E → X} (hG : Continuous G)
    (hcl : IsClosedMap G) (hfin : ∀ w, (G ⁻¹' { w }).Finite) {A B : Set P} (hAB : A ⊆ B)
    (hB : B ⊆ closure A)
    (hloc : ∀ x ∈ B, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ A)) {K : P → X}
    {L : P → E} (hK : ContinuousOn K B) (hL : ContinuousOn L A)
    (h : ∀ x ∈ A, G (L x) = K x) :
    ∃ L' : P → E, ContinuousOn L' B ∧ (∀ x ∈ A, L' x = L x) ∧ ∀ x ∈ B, G (L' x) = K x :=
  by
  classical
  have lim : ∀ x ∈ B, ∃ y, Tendsto L (𝓝[A] x) (𝓝 y) :=
    by
    intro x hx
    have ev : ∀ O, IsOpen O → G ⁻¹' {K x} ⊆ O → ∀ᶠ z in 𝓝[A] x, L z ∈ O := fun O hO hS =>
      by
      have h1 : (G '' Oᶜ)ᶜ ∈ 𝓝 (K x) :=
        (hcl _ hO.isClosed_compl).isOpen_compl.mem_nhds
          (by rintro ⟨y, hy, hy'⟩; exact hy (hS hy'))
      filter_upwards [((hK x hx).mono hAB) h1, self_mem_nhdsWithin] with z hz hzA
      by_contra hzO
      exact hz ⟨L z, hzO, h z hzA⟩
    obtain ⟨U, h1, h2⟩ := (hfin (K x)).t2_separation
    have h3 :=
      ev (⋃ y ∈ G ⁻¹' {K x}, U y) (isOpen_biUnion fun y _ => (h1 y).2) fun y hy =>
        mem_iUnion₂.2 ⟨y, hy, (h1 y).1⟩
    obtain ⟨V₀, hV₀, h4⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h3
    obtain ⟨V, hV, h5, h6⟩ := hloc x hx V₀ hV₀
    have hne : (V ∩ A).Nonempty := mem_closure_iff_nhds.1 (hB hx) V hV
    obtain ⟨z, hz⟩ := hne
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (h4 ⟨h5 hz.1, hz.2⟩ : L z ∈ ⋃ y ∈ G ⁻¹' {K x}, U y)
    have hrest : IsOpen (⋃ y' ∈ G ⁻¹' {K x} \ { y }, U y') :=
      isOpen_biUnion fun y' _ => (h1 y').2
    have h7 : L '' (V ∩ A) ⊆ U y :=
      by
      refine
        (h6.image L (hL.mono inter_subset_right)).subset_left_of_subset_union (h1 y).2 hrest
          ?_ ?_ ⟨L z, ⟨z, hz, rfl⟩, hzy⟩
      · exact disjoint_iUnion₂_right.2 fun y' hy' => h2 hy hy'.1 fun h => hy'.2 h.symm
      · rintro _ ⟨u, hu, rfl⟩
        obtain ⟨y', hy', hu'⟩ :=
          mem_iUnion₂.1 (h4 ⟨h5 hu.1, hu.2⟩ : L u ∈ ⋃ y ∈ G ⁻¹' {K x}, U y)
        by_cases h8 : y' = y
        · exact Or.inl (h8 ▸ hu')
        · exact Or.inr (mem_iUnion₂.2 ⟨y', ⟨hy', h8⟩, hu'⟩)
    refine ⟨y, fun O hO => mem_map.2 ?_⟩
    obtain ⟨O', k1, k2, k3⟩ := mem_nhds_iff.1 hO
    have h9 :=
      ev (O' ∪ ⋃ y' ∈ G ⁻¹' {K x} \ { y }, U y') (k2.union hrest) fun y' hy' =>
        by
        by_cases h8 : y' = y
        · exact Or.inl (h8 ▸ k3)
        · exact Or.inr (mem_iUnion₂.2 ⟨y', ⟨hy', h8⟩, (h1 y').1⟩)
    filter_upwards [h9, inter_mem_nhdsWithin A hV] with u hu huV'
    have huV : u ∈ V ∩ A := huV'.symm
    refine k1 (hu.resolve_right fun hu' => ?_)
    obtain ⟨y', hy', hu'⟩ := mem_iUnion₂.1 hu'
    exact Set.disjoint_left.1 (h2 hy hy'.1 fun h => hy'.2 h.symm) (h7 ⟨u, huV, rfl⟩) hu'
  have c := continuousOn_extendFrom hB lim
  have e : ∀ x ∈ A, extendFrom A L x = L x := fun x hx =>
    by
    have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
    exact extendFrom_eq (subset_closure hx) (hL x hx)
  refine ⟨extendFrom A L, c, e, fun x hx => ?_⟩
  have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hB hx)
  have h1 : Tendsto (fun z => G (extendFrom A L z)) (𝓝[A] x) (𝓝 (G (extendFrom A L x))) :=
    (hG.tendsto _).comp ((c x hx).mono hAB)
  exact
    tendsto_nhds_unique h1
      (((hK x hx).mono hAB).congr'
        (by filter_upwards [self_mem_nhdsWithin] with z hz using by rw [e z hz, h z hz]))

lemma loc_sq :
    ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
  fun x _ U hU => by
  obtain ⟨δ, h1, h2⟩ := Metric.mem_nhds_iff.1 hU
  exact
    ⟨ball x δ, ball_mem_nhds _ h1, h2,
      ((convex_ball x δ).inter ((convex_Icc 0 1).prod (convex_Ioo 0 1))).isPreconnected⟩

lemma loc_seg :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ Ioo (0 : ℝ) 1) :=
  fun x _ U hU => by
  obtain ⟨δ, h1, h2⟩ := Metric.mem_nhds_iff.1 hU
  exact
    ⟨ball x δ, ball_mem_nhds _ h1, h2,
      ((convex_ball x δ).inter (convex_Ioo 0 1)).isPreconnected⟩

lemma cl_sq : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ closure (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  rw [closure_prod_eq, closure_Icc, closure_Ioo zero_ne_one]

lemma cl_seg : Icc (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]

/-- homotopy lifting for a covering over an open surface -/
lemma lift_cov {G : ℂ → ℂ} {F : Set ℂ} (hG : IsCoveringMapOn G Fᶜ) {H : ℝ × ℝ → ℂ}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ Ioo 0 1))
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∉ F) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Ioo 0 1)) (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, G (γ t) = H (0, t)) :
    ∃ L : ℝ × ℝ → ℂ,
      ContinuousOn L (Icc 0 1 ×ˢ Ioo 0 1) ∧
        (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, G (L q) = H q) ∧
          ∀ t ∈ Ioo (0 : ℝ) 1, L (0, t) = γ t :=
  by
  set Y : Set ℂ := Fᶜ
  have cov : IsCoveringMap (Y.restrictPreimage G) := hG.isCoveringMap_restrictPreimage
  let h : C(I × Ioo (0 : ℝ) 1, Y) :=
    ⟨fun q => ⟨H (q.1.val, q.2.val), ha _ q.1.property _ q.2.property⟩,
      Continuous.subtype_mk (hH.comp_continuous (by fun_prop) fun q => ⟨q.1.property,
          q.2.property⟩) _⟩
  have hlY : ∀ x : Ioo (0 : ℝ) 1, γ x.val ∈ G ⁻¹' Y := fun x => by
    rw [mem_preimage, h0 _ x.property]; exact ha _ i0 _ x.property
  let l : C(Ioo (0 : ℝ) 1, G ⁻¹' Y) :=
    ⟨fun x => ⟨γ x.val, hlY x⟩,
      Continuous.subtype_mk (hγ.comp_continuous continuous_subtypeVal fun x => x.property) hlY⟩
  have H0 : ∀ a, h (0, a) = Y.restrictPreimage G (l a) := fun a =>
    Subtype.ext (h0 _ a.property).symm
  set M := cov.liftHomotopy h l H0
  have M1 := cov.liftHomotopy_lifts h l H0
  have M2 := cov.liftHomotopy_zero h l H0
  let L : ℝ × ℝ → ℂ := fun q =>
    if h : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 then (M (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)).val
    else 0
  have e :
    ∀ q (h : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1),
      L q = (M (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)).val :=
    fun q h => dite_eq_left h
  refine ⟨L, ?_, fun q hq => ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have :
      Continuous fun q : (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =>
        (M (⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩)).val :=
      by fun_prop
    convert this with q
    exact e _ q.property
  · rw [e q hq]; exact congrArg Subtype.val (congrFun M1 (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩))
  · rw [e (0, x) ⟨i0, hx⟩]; exact congrArg Subtype.val (M2 ⟨x, hx⟩)

/--
`G` is a covering of the complement of the closed set `F`, closed, with finite fibers: for us an
iterate of a polynomial or of a planar pair.
-/
structure Cov (G : ℂ → ℂ) (F : Set ℂ) : Prop where
  cont : Continuous G
  closed : IsClosedMap G
  fin : ∀ w, (G ⁻¹' { w }).Finite
  cov : IsCoveringMapOn G Fᶜ

namespace Cov
variable {G : ℂ → ℂ} {F : Set ℂ} (Γ : Cov G F)
include Γ

/-- homotopy lifting over the open surface -/
lemma lift_open {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H (Icc 0 1 ×ˢ Ioo 0 1))
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∉ F) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Ioo 0 1)) (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, G (γ t) = H (0, t)) :
    ∃ L : ℝ × ℝ → ℂ,
      ContinuousOn L (Icc 0 1 ×ˢ Ioo 0 1) ∧
        (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, G (L q) = H q) ∧
          ∀ t ∈ Ioo (0 : ℝ) 1, L (0, t) = γ t :=
  lift_cov Γ.cov hH ha hγ h0

open scoped Classical in
lemma small {O : Set ℂ} (hO : IsOpen O) (h : G ⁻¹' F ⊆ O) :
    ∃ W, IsOpen W ∧ F ⊆ W ∧ G ⁻¹' W ⊆ O :=
  ⟨(G '' Oᶜ)ᶜ, (Γ.closed _ hO.isClosed_compl).isOpen_compl, fun w hw => by
    rintro ⟨z, hz, rfl⟩; exact hz (h hw), fun z hz => by by_contra h; exact hz ⟨z, h, rfl⟩⟩

omit Γ in
lemma _root_.MLC.AlignM.OHtp.push {H : ℝ × ℝ → ℂ} (hc : Continuous G)
    (h : OHtp (G ⁻¹' F) H) : OHtp F fun q => G (H q) :=
  ⟨hc.comp_continuousOn h.cont, h.avoid, fun _ hO hF =>
    h.src _ (hO.preimage hc) (preimage_mono hF), fun _ hO hF =>
    h.tgt _ (hO.preimage hc) (preimage_mono hF)⟩

omit Γ in
lemma _root_.MLC.AlignM.OHom.push {γ δ : ℝ → ℂ} (hc : Continuous G)
    (h : OHom (G ⁻¹' F) γ δ) : OHom F (fun t => G (γ t)) fun t => G (δ t) :=
  by
  obtain ⟨H, h1, h2, h3⟩ := h
  exact ⟨_, h1.push hc, fun t ht => congrArg G (h2 t ht), fun t ht => congrArg G (h3 t ht)⟩

omit Γ in
lemma _root_.MLC.AlignM.OPath.push {γ : ℝ → ℂ} (hc : Continuous G) (h : OPath (G ⁻¹' F) γ) :
    OPath F fun t => G (γ t) :=
  ((OHom.refl h).push hc).left

lemma lift_ohtp {H : ℝ × ℝ → ℂ} (hH : OHtp F H) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioo 0 1))
    (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, G (γ t) = H (0, t)) :
    ∃ L : ℝ × ℝ → ℂ,
      OHtp (G ⁻¹' F) L ∧
        (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, G (L q) = H q) ∧
          ∀ t ∈ Ioo (0 : ℝ) 1, L (0, t) = γ t :=
  by
  obtain ⟨L, l1, l2, l3⟩ := Γ.lift_open hH.cont hH.avoid hγ h0
  refine
    ⟨L,
      ⟨l1, fun s hs t ht h => hH.avoid s hs t ht (l2 (s, t) ⟨hs, ht⟩ ▸ h), fun O hO hF =>
        ?_, fun O hO hF => ?_⟩,
      l2, l3⟩
  · obtain ⟨W, w1, w2, w3⟩ := Γ.small hO hF
    obtain ⟨δ, h1, h2⟩ := hH.src W w1 w2
    exact
      ⟨δ, h1, fun s hs t ht hd =>
        w3 (by rw [mem_preimage, l2 (s, t) ⟨hs, ht⟩]; exact h2 s hs t ht hd)⟩
  · obtain ⟨W, w1, w2, w3⟩ := Γ.small hO hF
    obtain ⟨δ, h1, h2⟩ := hH.tgt W w1 w2
    exact
      ⟨δ, h1, fun s hs t ht hd =>
        w3 (by rw [mem_preimage, l2 (s, t) ⟨hs, ht⟩]; exact h2 s hs t ht hd)⟩

/-- lifting a homotopy of landed paths -/
lemma lift_land {K : ℝ × ℝ → ℂ} (hK : LHtp F K) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, G (γ t) = K (0, t)) :
    ∃ L : ℝ × ℝ → ℂ,
      LHtp (G ⁻¹' F) L ∧
        (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G (L q) = K q) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, L (0, t) = γ t :=
  by
  obtain ⟨L₀, l1, l2, l3⟩ :=
    Γ.lift_open (hK.cont.mono (prod_mono_right Ioo_subset_Icc_self)) hK.avoid
      (hγ.mono Ioo_subset_Icc_self) fun t ht => h0 t (Ioo_subset_Icc_self ht)
  obtain ⟨L, k1, k2, k3⟩ :=
    ext_lift Γ.cont Γ.closed Γ.fin (prod_mono_right Ioo_subset_Icc_self) cl_sq loc_sq
      hK.cont l1 l2
  refine
    ⟨L,
      ⟨k1, fun s hs t ht h =>
        hK.avoid s hs t ht (k3 (s, t) ⟨hs, Ioo_subset_Icc_self ht⟩ ▸ h), fun s hs => ?_,
        fun s hs => ?_⟩,
      k3, fun t ht => ?_⟩
  · rw [mem_preimage, k3 (s, 0) ⟨hs, i0⟩]; exact hK.zero s hs
  · rw [mem_preimage, k3 (s, 1) ⟨hs, i1⟩]; exact hK.one s hs
  · have h1 : EqOn (fun t => L (0, t)) γ (Icc 0 1) :=
      EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1)
        (fun t ht => (k2 (0, t) ⟨i0, ht⟩).trans (l3 t ht))
        (k1.comp (by fun_prop) fun t ht => ⟨i0, ht⟩) hγ Ioo_subset_Icc_self cl_seg
    exact h1 ht

/-- two lifts of a path that agree at one time agree -/
lemma uniq {s : Set ℝ} (hs : IsPreconnected s) {γ δ : ℝ → ℂ} (hγ : ContinuousOn γ s)
    (hδ : ContinuousOn δ s) (h : ∀ t ∈ s, G (γ t) = G (δ t)) (ha : ∀ t ∈ s, G (γ t) ∉ F)
    {c : ℝ} (hc : c ∈ s) (h0 : γ c = δ c) : EqOn γ δ s :=
  Surf.lift_unique Γ.cov hs hγ hδ h ha hc h0

variable {C : Type*} [TopologicalSpace C] {N : Set ℂ} {e : C × ℝ → ℂ} {θ : ℂ → C}
  {r : ℂ → ℝ} (X : Collar F N e θ r)
include X

/-- **Landing in the covering surface** `ℂ \ G⁻¹(F)`. -/
theorem land {γ : ℝ → ℂ} (hγ : OPath (G ⁻¹' F) γ) :
    ∃ a : C(I, ℂ), Proper (G ⁻¹' F) a ∧ OHom (G ⁻¹' F) γ (op a) :=
  by
  obtain ⟨a, h1, H, h2, h3, h4, -⟩ := X.land (hγ.push Γ.cont)
  obtain ⟨L, l1, l2, l3⟩ := Γ.lift_ohtp h2 hγ.cont fun t ht => (h3 t ht).symm
  obtain ⟨β, b1, b2, b3⟩ :=
    ext_lift Γ.cont Γ.closed Γ.fin Ioo_subset_Icc_self cl_seg loc_seg
      (op_cont a).continuousOn (l1.slice i1).cont fun t ht =>
      (l2 (1, t) ⟨i1, ht⟩).trans (h4 t ht)
  refine ⟨pathOf β b1, proper_pathOf b1 ?_ ?_ fun t ht => ?_, L, l1, l3, fun t ht => ?_⟩
  · rw [mem_preimage, b3 0 i0, op_zero]; exact h1.1
  · rw [mem_preimage, b3 1 i1, op_one]; exact h1.2.1
  · rw [b2 t ht]; exact l1.avoid 1 i1 t ht
  · rw [op_pathOf b1 (Ioo_subset_Icc_self ht), b2 t ht]

/--
**Homotopy classes in the covering surface**: proper paths that are homotopic in the open surface
`ℂ \ G⁻¹(F)` are homotopic in the sense of `AmpFinal`.
-/
theorem hom_of_ohom {a b : C(I, ℂ)} (ha : Proper (G ⁻¹' F) a) (hb : Proper (G ⁻¹' F) b)
    (h : OHom (G ⁻¹' F) (op a) (op b)) : Hom (G ⁻¹' F) a b :=
  by
  obtain ⟨H, h1, h2, h3⟩ := h
  have hI := Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)
  have mh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := hI ih
  have pa :
    ∀ {c : C(I, ℂ)}, Proper (G ⁻¹' F) c → Proper F ((⟨G, Γ.cont⟩ : C(ℂ, ℂ)).comp c) :=
    fun h => h
  have oc : ∀ (c : C(I, ℂ)) t, op ((⟨G, Γ.cont⟩ : C(ℂ, ℂ)).comp c) t = G (op c t) :=
    fun _ _ => rfl
  obtain ⟨K, K₁, K₂, k, k1, k2, a1, a1', a2, a2', a3, a4, a4'⟩ :=
    X.unique (pa ha) (pa hb) (h1.push Γ.cont) (fun t ht => congrArg G (h2 t ht)) fun t ht =>
      congrArg G (h3 t ht)
  obtain ⟨L, l1, l2, l3⟩ :=
    Γ.lift_land k (op_cont a).continuousOn fun t ht => (a1 t ht).symm
  have a2c := LHtp.join k1 k i0 i1 a2
  obtain ⟨L₁, m1, m2, m3⟩ :=
    Γ.lift_land k1 (l1.slice i1) fun t ht => (l2 (1, t) ⟨i1, ht⟩).trans (a2c t ht).symm
  obtain ⟨L₂, n1, n2, n3⟩ :=
    Γ.lift_land k2 (op_cont b).continuousOn fun t ht => (a4 t ht).symm
  have vert :
    ∀ {M : ℝ × ℝ → ℂ},
      ContinuousOn M (Icc 0 1 ×ˢ Icc 0 1) →
        ContinuousOn (fun s => M (s, 1 / 2)) (Icc 0 1) :=
    fun h =>
    h.comp (by fun_prop) fun s hs =>
      ⟨hs, mh⟩
        -- the middle points
  have e1 : L (1, 1 / 2) = op a (1 / 2) :=
    Γ.uniq isPreconnected_Icc (vert l1.cont) (continuousOn_const (c := op a (1 / 2)))
      (fun s hs => (l2 (s, 1 / 2) ⟨hs, mh⟩).trans (a1' s))
      (fun s hs => by rw [l2 (s, 1 / 2) ⟨hs, mh⟩]; exact k.avoid s hs _ ih) i0 (l3 _ mh) i1
  have e2 : L₂ (1, 1 / 2) = op b (1 / 2) :=
    Γ.uniq isPreconnected_Icc (vert n1.cont) (continuousOn_const (c := op b (1 / 2)))
      (fun s hs => (n2 (s, 1 / 2) ⟨hs, mh⟩).trans (a4' s))
      (fun s hs => by rw [n2 (s, 1 / 2) ⟨hs, mh⟩]; exact k2.avoid s hs _ ih) i0 (n3 _ mh) i1
  have e3 : L₁ (1, 1 / 2) = H (1, 1 / 2) :=
    Γ.uniq isPreconnected_Icc (vert m1.cont)
      (h1.cont.comp (by fun_prop) fun s hs => ⟨hs, ih⟩)
      (fun s hs => (m2 (s, 1 / 2) ⟨hs, mh⟩).trans (a2' s hs))
      (fun s hs => by rw [m2 (s, 1 / 2) ⟨hs, mh⟩]; exact k1.avoid s hs _ ih) i0
      (by rw [m3 _ mh, e1]; exact (h2 _ ih).symm) i1
  have e4 : ∀ t ∈ Ioo (0 : ℝ) 1, L₁ (1, t) = L₂ (1, t) :=
    Γ.uniq isPreconnected_Ioo ((m1.slice i1).mono hI) ((n1.slice i1).mono hI)
      (fun t ht => by rw [m2 (1, t) ⟨i1, hI ht⟩, n2 (1, t) ⟨i1, hI ht⟩, a3 t ht])
      (fun t ht => by rw [m2 (1, t) ⟨i1, hI ht⟩]; exact k1.avoid 1 i1 t ht) ih
      (by rw [e3, e2]; exact h3 _ ih)
  have f1 : Hom (G ⁻¹' F) a (pathOf _ (l1.slice i1)) :=
    l1.hom l3 fun t ht => (op_pathOf (l1.slice i1) ht).symm
  have f2 : Hom (G ⁻¹' F) (pathOf _ (l1.slice i1)) (pathOf _ (n1.slice i1)) :=
    m1.hom (fun t ht => (m3 t ht).trans (op_pathOf (l1.slice i1) ht).symm) fun t ht =>
      (LHtp.join m1 n1 i1 i1 e4 t ht).trans (op_pathOf (n1.slice i1) ht).symm
  exact (f1.trans f2).trans (n1.hom n3 fun t ht => (op_pathOf (n1.slice i1) ht).symm).symm

end Cov
end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval Metric

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp Sys Kahn)
open _root_.MLC.Height (basin cyc)

/-! ## 5. The superstable model on the sphere -/

/--
`D` is a closed Jordan domain: compact, with interior points, and bounded by a simple closed curve.
-/
def JordanDomain (D : Set ℂ) : Prop :=
  IsCompact D ∧
    (interior D).Nonempty ∧
      ∃ J : ℝ → ℂ,
        ContinuousOn J (Icc 0 1) ∧ J 0 = J 1 ∧ InjOn J (Ico 0 1) ∧ frontier D = J '' Icc 0 1

/--
By the Schoenflies theorem a closed Jordan domain is a closed disk in a chart of the plane.
-/
lemma jordan_chart (hS : Annul.Schoenflies) {D : Set ℂ} (h : JordanDomain D) :
    ∃ g : ℂ ≃ₜ ℂ, g '' closedBall 0 1 = D :=
  by
  classical
  obtain ⟨h1, h2, J, j1, j2, j3, j4⟩ := h
  obtain ⟨g, hg⟩ := hS J j1 j2 j3
  refine ⟨g, ?_⟩
  set E := g ⁻¹' D with hE
  have e1 : IsCompact E := g.isCompact_preimage.2 h1
  have e2 : frontier E = sphere 0 1 := by
    rw [hE, ← g.preimage_frontier, j4, ← hg, preimage_image_eq _ g.injective]
  have e3 : (interior E).Nonempty := by
    rw [hE, ← g.preimage_interior]; exact h2.preimage g.surjective
  have dich :
    ∀ {s : Set ℂ}, IsPreconnected s → Disjoint s (sphere 0 1) → s ⊆ E ∨ Disjoint s E :=
    fun {s} hs hd =>
    by
    refine
      (hs.subset_or_subset isOpen_interior e1.isClosed.isOpen_compl
            (disjoint_compl_right.mono_left interior_subset) fun x hx => ?_).imp
        (fun h => h.trans interior_subset) fun h => Set.disjoint_left.2 h
    by_cases hxE : x ∈ E
    · refine
        Or.inl (by_contra fun h => Set.disjoint_left.1 hd hx (e2 ▸ ⟨subset_closure hxE, h⟩))
    · exact Or.inr hxE
  have out : Disjoint {w : ℂ | 1 < ‖w‖} E :=
    by
    refine (dich ?_ (Set.disjoint_left.2 fun w hw hw' => ?_)).resolve_left fun h => ?_
    · have := Annul.ext_conn 0
      simpa using this
    · have : 1 < ‖w‖ := hw
      rw [mem_sphere_zero_iff_norm] at hw'; linarith
    · obtain ⟨R, hR⟩ := e1.isBounded.exists_norm_le
      have h3 :=
        hR ((|R| + 2 : ℝ) : ℂ)
          (h
            (by
              rw [mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              linarith [abs_nonneg R]))
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
      linarith [le_abs_self R]
  have sub : E ⊆ closedBall 0 1 := fun w hw =>
    by
    by_contra h
    exact Set.disjoint_left.1 out (show 1 < ‖w‖ by simpa using h) hw
  have inn : ball (0 : ℂ) 1 ⊆ E :=
    by
    refine
      (dich (convex_ball _ _).isPreconnected
            (Set.disjoint_left.2 fun w hw hw' => ?_)).resolve_right
        fun h => ?_
    · rw [mem_ball_zero_iff] at hw; rw [mem_sphere_zero_iff_norm] at hw'; linarith
    · obtain ⟨w, hw⟩ := e3
      have h3 : interior E ⊆ interior (closedBall 0 1) := interior_mono sub
      rw [interior_closedBall _ one_ne_zero] at h3
      exact Set.disjoint_left.1 h (h3 hw) (interior_subset hw)
  have : E = closedBall 0 1 :=
    Subset.antisymm sub
      (by rw [← closure_ball (0 : ℂ) one_ne_zero]; exact closure_minimal inn e1.isClosed)
  rw [← this, hE, image_preimage_eq _ g.surjective]

/--
**PROVED** (`KahnTree.basinJordan`) [Kah06, 4.1] (textbook: the Fatou components of a hyperbolic
polynomial with connected Julia set are Jordan domains, [Mil00b, Lemma 4.6]; paper, A.3):
the closures of the components of the immediate basin of a superattracting quadratic polynomial
are closed Jordan domains.
-/
def BasinJordan : Prop :=
  ∀ (a : ℂ) (p : ℕ), 0 < p → Height.Model a p → ∀ i < p, JordanDomain (basin a p i)

lemma double_f (a : ℂ) : Surf.Dbl (f a) 0 :=
  by
  have h0 : f a 0 = a := by simp [f]
  have hc := Prim.f_cont a
  have hp := Height.isProperMap_f a
  have h2 : ∀ w ≠ f a 0, (f a ⁻¹' { w }).ncard = 2 := fun w hw =>
    PlanarPairs.f_two a (h0 ▸ hw)
  have hs : ∀ z, f a z = f a 0 → z = 0 := fun z hz => by
    rw [h0] at hz; unfold f at hz
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hz)
  refine ⟨hp, hs, h2, ?_⟩
  refine
    hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun w hw => finite_of_ncard_ne_zero (by rw [h2 w hw]; norm_num)) fun z hz => ?_
  have hz0 : z ≠ 0 := fun h => hz (by rw [h]; rfl)
  have hd : HasStrictDerivAt (f a) (2 * z) z :=
    by
    have : HasStrictDerivAt (fun w : ℂ => w ^ 2 + a) ((2 : ℕ) * z ^ (2 - 1)) z :=
      (hasStrictDerivAt_pow 2 z).add_const a
    have e : f a = fun w : ℂ => w ^ 2 + a := rfl
    rw [e]; simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using this
  have he := hd.hasStrictFDerivAt_equiv (mul_ne_zero two_ne_zero hz0)
  exact ⟨he.toOpenPartialHomeomorph (f a), he.mem_toOpenPartialHomeomorph_source, rfl⟩

section Basin
variable {a : ℂ} {p : ℕ}

/-- the closed immediate basins, indexed by residues -/
abbrev DD (a : ℂ) (p : ℕ) : ZMod p → Set ℂ := Surf.KK (basin a p) p

lemma un_DD [NeZero p] : (⋃ i, DD a p i) = cyc p (basin a p) := by
  ext z; simp only [Surf.KK, mem_iUnion, Height.cyc, mem_Iio]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨_, i.val_lt, hi⟩
  · rintro ⟨j, hj, hz⟩; exact ⟨(j : ZMod p), by rwa [ZMod.val_natCast_of_lt hj]⟩

/-- the basin of the `j`-th point of the cycle -/
def BB (a : ℂ) (p j : ℕ) : Set ℂ := {z | Tendsto (fun n => (f a)^[p * n] z) atTop (𝓝 ((f a)^[j] 0))}

lemma BB_step {j : ℕ} {z : ℂ} (h : z ∈ BB a p j) : f a z ∈ BB a p (j + 1) :=
  by
  have h3 := ((Prim.f_cont a).tendsto _).comp h
  simp only [BB, mem_ofPred_eq, Function.iterate_succ_apply']
  refine h3.congr fun n => ?_
  exact
    (Function.iterate_succ_apply' (f a) (p * n) z).symm.trans
      (Function.iterate_succ_apply (f a) (p * n) z)

lemma BB_per (H : (f a)^[p] 0 = 0) (j : ℕ) : BB a p (j + p) = BB a p j := by
  simp only [BB, Function.iterate_add_apply, H]

lemma BB_iter {j : ℕ} {z : ℂ} (h : z ∈ BB a p j) (n : ℕ) : (f a)^[n] z ∈ BB a p (j + n) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', ← add_assoc]; exact BB_step ih

lemma BB_back (hp : 0 < p) (H : (f a)^[p] 0 = 0) {j : ℕ} {z : ℂ}
    (h : f a z ∈ BB a p (j + 1)) : z ∈ BB a p j :=
  by
  have h1 := BB_iter h (p - 1)
  rw [← Function.iterate_succ_apply, show (p - 1).succ = p by omega,
    show j + 1 + (p - 1) = j + p by omega, BB_per H] at h1
  refine (tendsto_add_atTop_iff_nat 1).1 (h1.congr fun n => ?_)
  rw [← Function.iterate_add_apply, mul_add, mul_one]

lemma cen_mem (H : (f a)^[p] 0 = 0) (j : ℕ) : (f a)^[j] 0 ∈ BB a p j :=
  by
  have : ∀ n, (f a)^[p * n] ((f a)^[j] 0) = (f a)^[j] 0 := fun n => by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
      Function.iterate_mul, Function.iterate_fixed H]
  simp only [BB, mem_ofPred_eq, this]; exact tendsto_const_nhds

lemma BB_open (H : (f a)^[p] 0 = 0) {i : ℕ} (hi : i < p) : IsOpen (BB a p i) :=
  by
  have hfix : (f a)^[p] ((f a)^[i] 0) = (f a)^[i] 0 := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, H]
  have hder : HasDerivAt (f a)^[p] 0 ((f a)^[i] 0) :=
    by
    have h1 := hasDerivAt_iterate p a ((f a)^[i] 0)
    have h2 : mult p a ((f a)^[i] 0) = 0 :=
      by
      rcases Nat.eq_zero_or_pos i with rfl | h3
      · exact Finset.prod_eq_zero (Finset.mem_range.2 hi) (by simp)
      · refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : p - i < p)) ?_
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, H, mul_zero]
    rwa [h2] at h1
  have ho := PlanarPairs.isOpen_attr ((Prim.f_cont a).iterate p) hfix hder
  have e' : BB a p i = {w | Tendsto (fun n => ((f a)^[p])^[n] w) atTop (𝓝 ((f a)^[i] 0))} :=
    by ext w; simp only [BB, mem_ofPred_eq, ← Function.iterate_mul]
  rw [e']; exact ho

/-- the immediate basin -/
def UU (a : ℂ) (p j : ℕ) : Set ℂ := connectedComponentIn (BB a p j) ((f a)^[j] 0)

lemma basin_eq' (j : ℕ) : basin a p j = closure (UU a p j) := rfl

lemma UU_step (H : (f a)^[p] 0 = 0) (j : ℕ) : f a '' UU a p j ⊆ UU a p (j + 1) :=
  by
  refine
    (isPreconnected_connectedComponentIn.image (f a)
          (Prim.f_cont a).continuousOn).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (cen_mem H j), (Function.iterate_succ_apply' _ _ _).symm⟩
      ?_
  rintro _ ⟨z, hz, rfl⟩; exact BB_step (connectedComponentIn_subset _ _ hz)

/-- `P(D_j) = D_{j+1}` -/
lemma basin_onto (hp : 0 < p) (H : (f a)^[p] 0 = 0) {j : ℕ} (hj : j < p)
    (hc : IsCompact (basin a p j)) : f a '' basin a p j = basin a p (j + 1) :=
  by
  have hfc := Prim.f_cont a
  have hcl : IsClosed (f a '' closure (UU a p j)) := (hc.image hfc).isClosed
  refine
    Subset.antisymm
      ((image_closure_subset_closure_image hfc).trans (closure_mono (UU_step H j)))
      (closure_minimal ?_ hcl)
  have hop : IsOpen (f a '' UU a p j) := Prim.f_open a _ (BB_open H hj).connectedComponentIn
  refine
    (IsPreconnected.subset_of_closure_inter_subset isPreconnected_connectedComponentIn hop
          ⟨_, mem_connectedComponentIn (cen_mem H (j + 1)), (f a)^[j] 0,
            mem_connectedComponentIn (cen_mem H j),
            (Function.iterate_succ_apply' _ _ _).symm⟩
          ?_).trans
      (image_mono subset_closure)
  rintro v ⟨hv, hv'⟩
  obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono subset_closure) hcl hv
  refine ⟨x, ?_, rfl⟩
  have h1 : x ∈ BB a p j := BB_back hp H (connectedComponentIn_subset _ _ hv')
  have h2 : IsPreconnected (insert x (UU a p j)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hx subset_closure)
  exact
    h2.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn (cen_mem H j)))
      (insert_subset h1 (connectedComponentIn_subset _ _)) (mem_insert _ _)

lemma basin_neg (hp : 0 < p) (H : (f a)^[p] 0 = 0) {z : ℂ} (hz : z ∈ basin a p 0) :
    -z ∈ basin a p 0 :=
  by
  have hB : ∀ w ∈ BB a p 0, -w ∈ BB a p 0 := fun w hw =>
    BB_back hp H (by rw [Prim.f_neg]; exact BB_step hw)
  have h1 : (fun w : ℂ => -w) '' UU a p 0 ⊆ UU a p 0 :=
    by
    refine
      (isPreconnected_connectedComponentIn.image _
            continuous_neg.continuousOn).subset_connectedComponentIn
        ⟨_, mem_connectedComponentIn (cen_mem H 0), by simp⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; exact hB w (connectedComponentIn_subset _ _ hw)
  exact closure_mono h1 (image_closure_subset_closure_image continuous_neg ⟨z, hz, rfl⟩)

/-- The closed immediate basins form a cycle for `P`, in the sense of `MLC/Surface.lean`. -/
theorem cyc_model [NeZero p] (H : Height.Model a p)
    (hc : ∀ i < p, IsCompact (basin a p i)) : Surf.Cyc (f a) 0 (DD a p) :=
  by
  have hp := NeZero.pos p
  have h0 : (0 : ZMod p).val = 0 := ZMod.val_zero
  have hpp : basin a p p = basin a p 0 := by
    simp only [basin, H.per, Function.iterate_zero, id]
  have onto : ∀ i : ZMod p, f a '' DD a p i = DD a p (i + 1) := fun i =>
    by
    change f a '' basin a p i.val = basin a p (i + 1).val
    rw [basin_onto hp H.per i.val_lt (hc _ i.val_lt)]
    rcases (Nat.succ_le_of_lt i.val_lt : i.val + 1 ≤ p).eq_or_lt with h | h
    · have h5 : i + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add,
          show i.val + 1 = p from h, ZMod.natCast_self]
      rw [h5, h0, show i.val + 1 = p from h, hpp]
    · congr 1
      have : i + 1 = ((i.val + 1 : ℕ) : ZMod p) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast_of_lt h]
  refine
    ⟨fun i => hc _ i.val_lt, fun i =>
      ⟨⟨_, subset_closure (mem_connectedComponentIn (cen_mem H.per _))⟩,
        isPreconnected_connectedComponentIn.closure⟩,
      fun i j h => H.disj _ i.val_lt _ j.val_lt fun h' => h (ZMod.val_injective p h'), ?_,
      ?_, onto⟩
  · change (0 : ℂ) ∈ basin a p (0 : ZMod p).val
    rw [h0]; exact subset_closure (mem_connectedComponentIn (cen_mem H.per 0))
  · have h1 := onto 0
    rw [zero_add] at h1
    refine Subset.antisymm (fun z hz => ?_) (by rw [← h1]; exact subset_preimage_image _ _)
    rw [mem_preimage, ← h1] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    change z ∈ basin a p (0 : ZMod p).val
    change y ∈ basin a p (0 : ZMod p).val at hy
    rw [h0] at hy ⊢
    rcases Prim.f_eq hyz.symm with h | h
    · rwa [h]
    · rw [h]; exact basin_neg hp H.per hy

/-- charts of the closed basins -/
theorem exists_disks (hS : Annul.Schoenflies) (hBJ : BasinJordan) [NeZero p]
    (H : Height.Model a p) : ∃ g : ZMod p → ℂ ≃ₜ ℂ, Disks (DD a p) g :=
  by
  choose g hg using fun i : ZMod p =>
    jordan_chart hS (hBJ a p (NeZero.pos p) H i.val i.val_lt)
  exact
    ⟨g, hg, fun i j h => H.disj _ i.val_lt _ j.val_lt fun h' => h (ZMod.val_injective p h')⟩

end Basin

/-- disjoint disk neighborhoods from charts -/
lemma Disks.nbds {p : ℕ} [NeZero p] {D : ZMod p → Set ℂ} {g : ZMod p → ℂ ≃ₜ ℂ}
    (Δ : Disks D g) : ∃ W, Surf.Nbds D W :=
  by
  obtain ⟨ρ, h1, h2⟩ := Δ.width
  refine
    ⟨fun i => (g i).symm ⁻¹' ball 0 (1 + ρ), fun i => ?_, fun i x hx => ?_, fun i j hij =>
      Set.disjoint_left.2 fun x hx hx' => hij (h2 i j x ?_ ?_)⟩
  · have hc : Surf.Cell (ball (0 : ℂ) (1 + ρ)) :=
      by
      let u := OpenPartialHomeomorph.univBall (E := ℂ) (P := ℂ) 0 (1 + ρ)
      refine ⟨u, u.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _), ?_⟩
      rw [← image_univ, ← OpenPartialHomeomorph.univBall_source (0 : ℂ) (1 + ρ),
        u.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ (by linarith)]
    exact hc.preimage (g i).symm
  · have := Δ.mem_iff.1 hx
    simpa using this.trans_lt (by linarith)
  · have : ‖(g i).symm x‖ < 1 + ρ := by simpa using hx
    exact this.le
  · have : ‖(g j).symm x‖ < 1 + ρ := by simpa using hx'
    exact this.le

/--
The primary components of `F^{-t}(𝒦)` are open in it, so the other ones form a closed set.
-/
lemma rest_closed {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p] {K W : ZMod p → Set ℂ}
    (B : Surf.Dbl F x₀) (C : Surf.Cyc F x₀ K) (N : Surf.Nbds K W) (n : ℕ) :
    IsClosed (Surf.Tn F K n \ ⋃ i, K i) :=
  by
  have hT : IsClosed (Surf.Tn F K n) :=
    (isClosed_iUnion_of_finite fun i => (C.compact i).isClosed).preimage (B.cont.iterate n)
  have key : ∀ j : ZMod p, ∃ O, IsOpen O ∧ O ∩ Surf.Tn F K n = K j := fun j =>
    by
    obtain ⟨z, hz⟩ := (C.conn j).nonempty
    exact
      ⟨_, (Surf.level B C N _ n z (N.sub _ (C.maps_iter hz n))).1.isOpen,
        Surf.prim_aux B C N n j z hz⟩
  choose O h1 h2 using key
  have : Surf.Tn F K n \ ⋃ i, K i = Surf.Tn F K n \ ⋃ i, O i :=
    by
    ext z; constructor
    · rintro ⟨h3, h4⟩
      exact
        ⟨h3, fun h => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact h4 (mem_iUnion.2 ⟨i, h2 i ▸ ⟨hi, h3⟩⟩)⟩
    · rintro ⟨h3, h4⟩
      exact
        ⟨h3, fun h => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 h; rw [← h2 i] at hi
          exact h4 (mem_iUnion.2 ⟨i, hi.1⟩)⟩
  rw [this]; exact hT.sdiff (isOpen_iUnion h1)

/-- the sphere -/
abbrev Sph : Type := OnePoint ℂ

/-- `P` on the sphere -/
def fS (a : ℂ) : C(Sph, Sph) := ⟨OnePoint.map (f a), OnePoint.continuous_map (Prim.f_cont a) (by
  rw [coclosedCompact_eq_cocompact];
        exact (isProperMap_iff_tendsto_cocompact.1 (Height.isProperMap_f a)).2)⟩

@[simp] lemma fS_coe (a z : ℂ) : fS a (z : Sph) = (f a z : ℂ) := rfl

/--
**The Hubbard tree** [Jas26a, 2.5]: the union of `D` and of the regulated arcs between the centers
of the disks. `φ` are the coordinates of the Fatou components of
`MLC/PrimModel.lean`, whose radii are the internal rays; `Prim.seg` is the regulated arc of
Appendix A.3.
-/
def tree (a : ℂ) (p : ℕ) (φ : Set ℂ → ℂ → ℂ) : Set ℂ :=
  (⋃ i, DD a p i) ∪
    ⋃ i ∈ Iio p, ⋃ j ∈ Iio p, Prim.seg (Prim.fill a) φ (Thurston.z a i) (Thurston.z a j)

/-- **The superstable model as a `Sys`.** All fields are proved. -/
@[reducible]
def sys (hS : Annul.Schoenflies) (hBJ : BasinJordan) (a : ℂ) (p : ℕ) [NeZero p]
    (φ : Set ℂ → ℂ → ℂ) (H : Height.Model a p) : Sys p
    where
  S := Sph
  f := fS a
  D i := (↑) '' DD a p i
  Out := { OnePoint.infty }
  T := (↑) '' tree a p φ
  D_closed
    i :=
    OnePoint.isClosed_image_coe.2
      ⟨isClosed_closure, (hBJ a p (NeZero.pos p) H _ i.val_lt).1⟩
  D_disj i j
    h :=
    (disjoint_image_iff OnePoint.coe_injective).2
      (H.disj _ i.val_lt _ j.val_lt fun h' => h (ZMod.val_injective p h'))
  Out_closed := OnePoint.isClosed_infty
  D_Out i := by rw [Set.disjoint_singleton_right]; exact OnePoint.infty_notMem_image_coe
  f_D
    i := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, (cyc_model H fun i hi => (hBJ a p (NeZero.pos p) H i hi).1).maps hz, rfl⟩
  f_Out := by
    ext x; induction x using OnePoint.rec with
    | infty => simp [fS]
    | coe z => simp
  iso := by
    have hC := cyc_model H fun i hi => (hBJ a p (NeZero.pos p) H i hi).1
    obtain ⟨g, Δ⟩ := exists_disks hS hBJ H
    obtain ⟨W, N⟩ := Δ.nbds
    have h1 := rest_closed (double_f a) hC N 1
    have h2 : IsCompact (Surf.Tn (f a) (DD a p) 1 \ ⋃ i, DD a p i) :=
      ((Height.isProperMap_f a).isCompact_preimage
            (isCompact_iUnion fun i => hC.compact i)).of_isClosed_subset
        h1 sdiff_subset
    have h3 :
      (fS a ⁻¹' ⋃ j, ((↑) '' DD a p j : Set Sph)) \ (⋃ j, ((↑) '' DD a p j : Set Sph)) =
        (↑) '' (Surf.Tn (f a) (DD a p) 1 \ ⋃ i, DD a p i) :=
      by
      rw [← image_iUnion]
      ext x;
      induction x using OnePoint.rec with
      | infty => simp [fS]
      | coe z => simp [Surf.Tn]
    rw [h3]; exact OnePoint.isClosed_image_coe.2 ⟨h1, h2⟩

end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval Metric

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp Sys Kahn)
open _root_.MLC.Height (basin cyc)

/-! ## 6. The covering maps of the model -/

lemma isClosedMap_of_dbl {F : ℂ → ℂ} {x₀ : ℂ} (B : Surf.Dbl F x₀) (n : ℕ) : IsClosedMap F^[n] := by
  induction n with
  | zero => exact IsClosedMap.id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp B.proper.isClosedMap

/-- `F^n` is a covering over the complement of the cycle of continua. -/
lemma cov_iter' {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ}
    (B : Surf.Dbl F x₀) (C : Surf.Cyc F x₀ K) (n : ℕ) : Cov F^[n] (⋃ i, K i) :=
  ⟨B.cont.iterate n, isClosedMap_of_dbl B n, fun w => B.finite_pre (finite_singleton w) n,
    (B.cov_iter n).mono
      (compl_subset_compl.2
        (by
          rintro _ ⟨k, -, rfl⟩
          exact mem_iUnion.2 ⟨_, C.maps_iter C.crit (k + 1)⟩))⟩

/-- `F` is a covering over the complement of `F^{-n}(𝒦)`. -/
lemma cov_step {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ}
    (B : Surf.Dbl F x₀) (C : Surf.Cyc F x₀ K) (n : ℕ) : Cov F (Surf.Tn F K n) :=
  ⟨B.cont, B.proper.isClosedMap, fun w => by
    simpa using B.finite_pre (finite_singleton w) 1,
    (by simpa using B.cov_iter 1 : IsCoveringMapOn F _).mono
      (compl_subset_compl.2
        (by
          rintro _ ⟨k, hk, rfl⟩
          obtain rfl : k = 0 := by have : k < 1 := hk; omega
          exact
            mem_iUnion.2 ⟨_, by
              rw [← Function.iterate_add_apply]
              exact C.maps_iter C.crit (n + (0 + 1))⟩))⟩

/-- the point of the plane -/
def dn (x : Sph) : ℂ := x.elim 0 id
@[simp] lemma dn_coe (z : ℂ) : dn z = z := rfl
lemma coe_dn {x : Sph} (h : x ≠ OnePoint.infty) : ((dn x : ℂ) : Sph) = x := by
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z => rfl
lemma dn_cont : ContinuousOn dn {OnePoint.infty}ᶜ := fun x hx => by
  induction x using OnePoint.rec with
  | infty => exact (hx rfl).elim
  | coe z =>
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, OnePoint.nhds_coe_eq, tendsto_map'_iff]; exact tendsto_id

/-- the inclusion of the plane -/
def inc : C(ℂ, Sph) := ⟨(↑), OnePoint.continuous_coe⟩
@[simp] lemma inc_apply (z : ℂ) : inc z = (z : Sph) := rfl

section Model
variable (hS : Annul.Schoenflies) (hBJ : BasinJordan) (a : ℂ) (p : ℕ) [NeZero p]
  (φ : Set ℂ → ℂ → ℂ) (H : Height.Model a p)

/-- `P^{-t}(D)` in the plane -/
abbrev DT (a : ℂ) (p : ℕ) (t : ℕ) : Set ℂ := Surf.Tn (f a) (DD a p) t

lemma it_coe (t : ℕ) (z : ℂ) : (fS a)^[t] (z : Sph) = ((f a)^[t] z : ℂ) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fS_coe, ih]

lemma coe_Dl (t : ℕ) (z : ℂ) : (z : Sph) ∈ (sys hS hBJ a p φ H).Dl t ↔ z ∈ DT a p t := by
  change (fS a)^[t] (z : Sph) ∈ (⋃ j, ((↑) '' DD a p j : Set Sph)) ↔ _
  rw [it_coe, ← image_iUnion]; simp [Surf.Tn]

lemma coe_Fl (t : ℕ) (z : ℂ) : (z : Sph) ∈ (sys hS hBJ a p φ H).Fl t ↔ z ∈ DT a p t := by
  rw [Sys.Fl, mem_union, coe_Dl]
  exact or_iff_left fun h => OnePoint.coe_ne_infty z h

lemma pre_Fl (t : ℕ) : inc ⁻¹' (sys hS hBJ a p φ H).Fl t = DT a p t :=
  ext fun z => coe_Fl hS hBJ a p φ H t z

lemma infty_Fl (t : ℕ) : (OnePoint.infty : Sph) ∈ (sys hS hBJ a p φ H).Fl t := Or.inr rfl

lemma fS_closed : IsClosedMap (fS a) := (fS a).continuous.isClosedMap

lemma fS_fin (w : Sph) : (fS a ⁻¹' {w}).Finite := by
  induction w using OnePoint.rec with
  | infty =>
    refine (finite_singleton (OnePoint.infty : Sph)).subset fun x hx => ?_
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact (OnePoint.coe_ne_infty _ hx).elim
  | coe w =>
    have h1 : (f a ⁻¹' {w}).Finite := by simpa using (double_f a).finite_pre (finite_singleton w) 1
    refine (h1.image ((↑) : ℂ → Sph)).subset fun x hx => ?_
    induction x using OnePoint.rec with
    | infty => exact (OnePoint.infty_ne_coe _ hx).elim
    | coe z => exact ⟨z, OnePoint.coe_injective hx, rfl⟩

/-- **Homotopy lifting for the model**, `Kahn.lift_hom`: proved. -/
theorem lift_hom_model (l : ℕ) (x x₀ : C(I, Sph))
    (hx : Proper ((sys hS hBJ a p φ H).Fl (l + 1)) x)
    (h : Hom ((sys hS hBJ a p φ H).Fl l) ((fS a).comp x) x₀) :
    ∃ x', Hom ((sys hS hBJ a p φ H).Fl (l + 1)) x x' ∧ (fS a).comp x' = x₀ :=
  by
  have hC := cyc_model H fun i hi => (hBJ a p (NeZero.pos p) H i hi).1
  obtain ⟨K, k0, k1, k2⟩ := AmpFinal.hom_iff.1 h
  let pr : ℝ → I := projIcc 0 1 zero_le_one
  have hpr : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), pr t = ⟨t, ht⟩ := fun t ht => projIcc_of_mem _ ht
  have prI : ∀ t : I, pr t = t := fun t => projIcc_val _ t
  let k : ℝ × ℝ → Sph := fun q => K (pr q.1, pr q.2)
  have kc : Continuous k := K.continuous.comp (by fun_prop)
  have pne : ∀ t ∈ Ioo (0 : ℝ) 1, pr t ≠ 0 ∧ pr t ≠ 1 := fun t ht =>
    by
    rw [hpr t (Ioo_subset_Icc_self ht)]
    exact
      ⟨fun h => ht.1.ne' (congrArg Subtype.val h), fun h =>
        ht.2.ne (congrArg Subtype.val h)⟩
  have kF : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, k (s, t) ∉ (sys hS hBJ a p φ H).Fl l := fun s t ht =>
    (k2 (pr s)).2.2 _ (pne t ht).1 (pne t ht).2
  have xF : ∀ t ∈ Ioo (0 : ℝ) 1, x (pr t) ∉ (sys hS hBJ a p φ H).Fl (l + 1) := fun t ht =>
    hx.2.2 _ (pne t ht).1 (pne t ht).2
  have ni : ∀ {n y}, y ∉ (sys hS hBJ a p φ H).Fl n → y ≠ OnePoint.infty := fun {n y} h h' =>
    h (h' ▸ infty_Fl hS hBJ a p φ H n)
  obtain ⟨L, l1, l2, l3⟩ :=
    (cov_step (double_f a) hC l).lift_open (H := fun q => dn (k q)) (γ := fun t =>
      dn (x (pr t))) (dn_cont.comp kc.continuousOn fun q hq => ni (kF q.1 q.2 hq.2))
      (fun s _ t ht h =>
        kF s t ht (by
          have hf := (coe_Fl hS hBJ a p φ H l _).2 h
          rwa [coe_dn (ni (kF s t ht))] at hf))
      (dn_cont.comp (x.continuous.comp continuous_projIcc).continuousOn fun t ht =>
        ni (xF t ht))
      (fun t ht =>
        by
        have h1 : k (0, t) = fS a (x (pr t)) := by
          simp only [k]
          rw [show pr 0 = 0 from projIcc_left _, k0]
          rfl
        rw [h1]
        conv_rhs => rw [← coe_dn (ni (xF t ht))]
        rfl)
  have sq : Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono_right Ioo_subset_Icc_self
  obtain ⟨M, m1, m2, m3⟩ :=
    ext_lift (G := fS a) (L := fun q => ((L q : ℂ) : Sph)) (fS a).continuous (fS_closed a)
      (fS_fin a) sq cl_sq loc_sq kc.continuousOn
      (OnePoint.continuous_coe.comp_continuousOn l1) fun q hq => by
      rw [fS_coe, l2 q hq, coe_dn (ni (kF q.1 q.2 hq.2))]
  have m0 : ∀ t ∈ Icc (0 : ℝ) 1, M (0, t) = x (pr t) := fun t ht =>
    EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1) (f := fun t => M (0, t)) (g := fun t =>
      x (pr t))
      (fun t ht => by
        change M (0, t) = _
        rw [m2 (0, t) ⟨i0, ht⟩, l3 t ht, coe_dn (ni (xF t ht))])
      (m1.comp (by fun_prop) fun t ht => ⟨i0, ht⟩)
      (x.continuous.comp continuous_projIcc).continuousOn Ioo_subset_Icc_self cl_seg ht
  let J : C(I × I, Sph) :=
    ⟨fun q => M (q.1, q.2), m1.comp_continuous (by fun_prop) fun q => ⟨q.1.property, q.2.property⟩⟩
  have hJ : ∀ s t : I, fS a (J (s, t)) = K (s, t) := fun s t =>
    by
    have := m3 ((s : ℝ), (t : ℝ)) ⟨s.property, t.property⟩
    simp only [k, prI] at this; exact this
  refine
    ⟨J.curry 1, AmpFinal.hom_iff.2 ⟨J, fun t => ?_, fun t => rfl, fun s => ?_⟩,
      ContinuousMap.ext fun t => ?_⟩
  · exact (m0 t t.property).trans (by rw [prI])
  · have hf :
      ∀ t,
        J (s, t) ∈ (sys hS hBJ a p φ H).Fl (l + 1) ↔ K (s, t) ∈ (sys hS hBJ a p φ H).Fl l :=
      fun t => by rw [Sys.Fl_succ, ← hJ]; rfl
    exact
      ⟨(hf 0).2 (k2 s).1, (hf 1).2 (k2 s).2.1, fun t h0 h1 h =>
        (k2 s).2.2 t h0 h1 ((hf t).1 h)⟩
  · exact (hJ 1 t).trans (k1 t)

end Model

/-! ## 7. The remaining properties of the model -/

/--
`F` is the union of at least two disjoint closed disks of the plane and of `∞`: the holes of a
sphere with at least three holes.
-/
def Holes (F : Set Sph) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (_ : Nontrivial ι) (D : ι → Set ℂ) (g : ι → ℂ ≃ₜ ℂ),
    Disks D g ∧ F = (↑) '' (⋃ i, D i) ∪ { OnePoint.infty }

/--
**PROVED** in `MLC/PlaneArcsB.lean` (`PlaneArcs.outerArc`; first step of the proof of [Kah06,
Lemma 5.4]). Finitely many embedded arcs between the disks, any two disjoint or with the same
range,
leave room for an embedded arc from a disk to `∞`: the unbounded component of the complement of
the disks and arcs touches a disk.
-/
def OuterArc : Prop :=
  ∀ F,
    Holes F →
      ∀ L : List C(I, Sph),
        (∀ x ∈ L,
            Proper F x ∧
              x 0 ≠ OnePoint.infty ∧ x 1 ≠ OnePoint.infty ∧ Function.Injective x) →
          (∀ x ∈ L, ∀ y ∈ L, range x = range y ∨ Disjoint (range x) (range y)) →
            ∃ γ,
              (Proper F γ ∧
                  γ 0 ≠ OnePoint.infty ∧ γ 1 = OnePoint.infty ∧ Function.Injective γ) ∧
                ∀ x ∈ L, Disjoint (range x) (range γ)

/--
What [Kah06, Section 4] proves about the superstable polynomial `P = f a` alone. **ACCEPTED**.
Kahn states it for exactly this situation: a superstable quadratic polynomial, with `D` the union
of the
closures of the components of the immediate basin; only the comparison with an actual map ([Kah06,
Lemma 4.1]) is less general than what the paper needs, and it is not here.
-/
structure KahnTree {p : ℕ} [NeZero p] (M : Sys p) : Prop where
  /-- [Kah06, Lemma 4.11], with 4.12 and 4.13 -/
  vert : ∀ γ₀ γ, M.VArc 0 γ₀ → M.VArc 0 γ → (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M.T) → M.Iter γ₀ γ
  /-- [Kah06, Lemma 5.4, last step of the proof; the observation in 4.9] -/
  last :
    ∀ b,
      M.HArc 0 b →
        (∀ γ, M.VArc 0 γ → (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M.T) → Dj (M.Fl 0) b γ) →
          M.Aligned 0 b
  /-- [Kah06, 4.2, 4.3] -/
  ends_ne : ∀ l x, M.HArc l x → M.Aligned l x → M.comp l (x 0) ≠ M.comp l (x 1)
  /-- [Kah06, 4.3, 4.7]: a tree of complete graphs, with `P^l` injective on flags -/
  blocks :
    ∃ B : ∀ l, Amp.Blocks.{0, 0} (M.H l),
      ∀ l (Q : (B l).B) x x',
        M.HArc l x →
          M.Aligned l x →
            M.HArc l x' →
              M.Aligned l x' →
                M.comp l (x 0) = M.comp l (x' 0) →
                  M.comp l (x 0) ∈ (B l).verts Q →
                    M.comp l (x 1) ∈ (B l).verts Q →
                      M.comp l (x' 1) ∈ (B l).verts Q →
                        Hom (M.Fl 0) ((M.it l).comp x) ((M.it l).comp x') →
                          Hom (M.Fl l) x x'
  /-- [Kah06, Corollary 4.10]; the paper reproves it in A.5 -/
  dist :
    ∀ l,
      1 ≤ l →
        ∀ x,
          M.HArc 0 x →
            M.Aligned 0 x →
              2 ^ l ≤ (M.H (p * l)).dist (M.comp (p * l) (x 0)) (M.comp (p * l) (x 1))

/--
**PROVED where used** (`ArcSys.kahnFact`) [Kah06, Section 4]: `KahnTree` for all superstable
quadratic polynomials of period at least 2, with their Hubbard trees.
-/
def KahnFact (hS : Annul.Schoenflies) (hBJ : BasinJordan) : Prop :=
  ∀ (a : ℂ) (p : ℕ) [NeZero p] (φ : Set ℂ → ℂ → ℂ) (H : Height.Model a p),
    2 ≤ p → Prim.Model a p φ → KahnTree (sys hS hBJ a p φ H)

/-- the components of `P⁻¹(D)`: the `D_i` and, for `i ≠ 0`, the `-D_i` -/
def D1 (a : ℂ) (p : ℕ) : ZMod p ⊕ { i : ZMod p // i ≠ 0 } → Set ℂ :=
  Sum.elim (DD a p) fun i => (Homeomorph.neg ℂ) '' DD a p i

section Holes1
variable (hS : Annul.Schoenflies) (hBJ : BasinJordan) {a : ℂ} {p : ℕ} [NeZero p]
  (H : Height.Model a p)
include hS hBJ H

lemma neg_disj {i : ZMod p} (hi : i ≠ 0) {x : ℂ} (hx : x ∈ DD a p i) : -x ∉ DD a p i :=
  fun hx' =>
  by
  have hC := cyc_model H fun i hi => (hBJ a p (NeZero.pos p) H i hi).1
  obtain ⟨g, Δ⟩ := exists_disks hS hBJ H
  obtain ⟨W, N⟩ := Δ.nbds
  have B := double_f a
  have hz : f a x ∈ W (i + 1) := N.sub _ (hC.maps hx)
  have h0 : f a 0 ∉ W (i + 1) := fun h =>
    by
    have h1 := N.sub _ (hC.maps hC.crit)
    exact
      Set.disjoint_left.1 (N.disj (0 + 1) (i + 1) fun h => hi (add_right_cancel h).symm) h1
        h
  rcases (B.step (N.cell (i + 1)) hz).2 with ⟨-, -, s, -, hs, hs'⟩ | ⟨-, h, -⟩
  · have hsub :
      ∀ {Y : Set ℂ},
        IsPreconnected Y →
          (∃ y ∈ Y, y ∈ DD a p i) →
            (∀ y ∈ Y, f a y ∈ DD a p (i + 1)) →
              x ∈ Y → Y ⊆ connectedComponentIn (f a ⁻¹' W (i + 1)) x :=
      fun hY _ h hxY => hY.subset_connectedComponentIn hxY fun y hy => N.sub _ (h y hy)
    have h1 :=
      hsub (hC.conn i).isPreconnected ⟨x, hx, hx⟩ (fun y hy => hC.maps hy) hx (a := -x) hx'
    have h2 : x ∈ connectedComponentIn (f a ⁻¹' W (i + 1)) x := mem_connectedComponentIn hz
    rw [← hs'] at h1 h2
    obtain ⟨u, hu, hu'⟩ := h1
    obtain ⟨v, hv, hv'⟩ := h2
    have h3 : u = v := by rw [← hs u hu, ← hs v hv, hu', hv', Prim.f_neg]
    have h4 : x = 0 := by
      have : -x = x := by rw [← hu', ← hv', h3]
      exact self_eq_neg.1 this.symm
    exact Set.disjoint_left.1 (hC.disj 0 i (Ne.symm hi)) hC.crit (h4 ▸ hx)
  · exact h0 h

lemma disks1 : ∃ g, Disks (D1 a p) g :=
  by
  have hC := cyc_model H fun i hi => (hBJ a p (NeZero.pos p) H i hi).1
  obtain ⟨g, Δ⟩ := exists_disks hS hBJ H
  refine ⟨Sum.elim g fun i => (g i).trans (Homeomorph.neg ℂ), ?_, ?_⟩
  · rintro (i | i)
    · exact Δ.im i
    · change (Homeomorph.neg ℂ ∘ g i) '' _ = Homeomorph.neg ℂ '' _
      rw [image_comp, Δ.im]
  · have key : ∀ i j : ZMod p, ∀ x ∈ DD a p i, ∀ y ∈ DD a p j, f a x = f a y → i = j :=
      fun i j x hx y hy h => by
      by_contra hij
      exact
        Set.disjoint_left.1 (hC.disj (i + 1) (j + 1) fun h => hij (add_right_cancel h))
          (hC.maps hx) (h ▸ hC.maps hy)
    have k2 :
      ∀ (i : ZMod p) (j : { j : ZMod p // j ≠ 0 }),
        Disjoint (DD a p i) ((Homeomorph.neg ℂ) '' DD a p j) :=
      fun i j =>
      Set.disjoint_left.2 fun x hx => by
        rintro ⟨y, hy, rfl⟩
        obtain rfl := key i j _ hx y hy (Prim.f_neg _ _)
        exact neg_disj hS hBJ H j.property hy hx
    rintro (i | i) (j | j) hij
    · exact hC.disj _ _ fun h => hij (h ▸ rfl)
    · exact k2 i j
    · exact (k2 j i).symm
    · refine
        (disjoint_image_iff (Homeomorph.neg ℂ).injective).2
          (hC.disj _ _ fun h => hij (congrArg _ (Subtype.ext h)))

omit hS in
lemma un_D1 : ⋃ i, D1 a p i = DT a p 1 := by
  have hC := cyc_model H fun i hi => (hBJ a p (NeZero.pos p) H i hi).1
  ext x; simp only [mem_iUnion, Surf.Tn, mem_preimage, Function.iterate_one]
  constructor
  · rintro ⟨i | i, hx⟩
    · exact ⟨_, hC.maps hx⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨_, by change f a (-y) ∈ _; rw [Prim.f_neg]; exact hC.maps hy⟩
  · rintro ⟨i, hx⟩
    have h1 := hC.onto (i - 1)
    rw [sub_add_cancel] at h1
    rw [← h1] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rcases Prim.f_eq hyx.symm with h | h
    · exact ⟨Sum.inl (i - 1), h ▸ hy⟩
    · by_cases h0 : i - 1 = 0
      · refine ⟨Sum.inl 0, ?_⟩
        have : f a x ∈ DD a p (0 + 1) := by rw [← hyx]; exact hC.maps (h0 ▸ hy)
        rw [zero_add] at this
        have h5 : x ∈ f a ⁻¹' DD a p 1 := this
        rw [hC.pre] at h5; exact h5
      · exact ⟨Sum.inr ⟨_, h0⟩, y, hy, h.symm⟩

lemma holes0 (φ : Set ℂ → ℂ → ℂ) (hp : 2 ≤ p) : Holes ((sys hS hBJ a p φ H).Fl 0) := by
  obtain ⟨g, Δ⟩ := exists_disks hS hBJ H
  have : Fact (1 < p) := ⟨hp⟩
  exact ⟨ZMod p, inferInstance, inferInstance, DD a p, g, Δ, by rw [image_iUnion]; rfl⟩

/--
**The model has all the properties that `AmpFinal` uses.** `lift_hom` is proved, `outer` comes
from the topology of a sphere with holes, the rest is [Kah06, Section 4].
-/
def kahn (φ : Set ℂ → ℂ → ℂ) (hp : 2 ≤ p) (hP : Prim.Model a p φ) (hO : OuterArc)
    (hK : KahnFact hS hBJ) : Kahn (sys hS hBJ a p φ H) :=
  have K := hK a p φ H hp hP
  have ne : ∀ {l} {x : Sph}, x ∈ (sys hS hBJ a p φ H).Dl l → x ≠ OnePoint.infty :=
    fun {l x} hx h => Set.disjoint_left.1 ((sys hS hBJ a p φ H).Dl_Out l) hx h
  have inD :
    ∀ {l} {x : Sph},
      x ∈ (sys hS hBJ a p φ H).Fl l → x ≠ OnePoint.infty → x ∈ (sys hS hBJ a p φ H).Dl l :=
    fun h h' => h.resolve_right h'
  { lift_hom := lift_hom_model hS hBJ a p φ H
    outer := fun L hL hd =>
      by
      obtain ⟨γ, h1, h2⟩ :=
        hO _ (holes0 hS hBJ H φ hp) L
          (fun x hx => ⟨(hL x hx).1, ne (hL x hx).2.1, ne (hL x hx).2.2.1, (hL x hx).2.2.2⟩)
          hd
      exact
        ⟨γ, ⟨h1.1, inD h1.1.1 h1.2.1, h1.2.2.1, γ, AmpFinal.Hom.refl h1.1, h1.2.2.2⟩, h2⟩
    vert := K.vert
    last := K.last
    ends_ne := K.ends_ne
    blocks := K.blocks.choose
    flag_inj := K.blocks.choose_spec
    dist := K.dist }

end Holes1
end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval Metric

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp Sys Kahn)
open _root_.MLC.Height (basin cyc HomeoOn Outer Htpy)

/-! ## 8. Identifications of surfaces, and how they move arcs -/

/--
`h`, with inverse `k`, identifies the surface `ℂ \ D` with `U \ 𝒦`, and the ends at `D` with the
ends at `𝒦`.
-/
structure Ident (h k : ℂ → ℂ) (D 𝒦 U : Set ℂ) : Prop where
  hc : ContinuousOn h Dᶜ
  hm : MapsTo h Dᶜ (U \ 𝒦)
  kc : ContinuousOn k (U \ 𝒦)
  km : MapsTo k (U \ 𝒦) Dᶜ
  kh : ∀ z ∉ D, k (h z) = z
  hk : ∀ w ∈ U \ 𝒦, h (k w) = w
  up : ∀ O, IsOpen O → 𝒦 ⊆ O → ∃ O', IsOpen O' ∧ D ⊆ O' ∧ ∀ z ∈ O' \ D, h z ∈ O
  dn : ∀ O, IsOpen O → D ⊆ O → ∃ O', IsOpen O' ∧ 𝒦 ⊆ O' ∧ ∀ w ∈ (O' ∩ U) \ 𝒦, k w ∈ O

/-- homotopy of proper paths of the open surface `V \ F` -/
def OHomV (V F : Set ℂ) (γ δ : ℝ → ℂ) : Prop :=
  ∃ H,
    OHtp F H ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ V) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, H (0, t) = γ t) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, H (1, t) = δ t

namespace OHomV
variable {V V' F : Set ℂ} {γ δ ε γ' δ' : ℝ → ℂ}

lemma ohom (h : OHomV V F γ δ) : OHom F γ δ := by
  obtain ⟨H, h1, -, h2, h3⟩ := h; exact ⟨H, h1, h2, h3⟩
lemma memL (h : OHomV V F γ δ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : γ t ∈ V := by
  obtain ⟨H, -, h1, h2, -⟩ := h; exact h2 t ht ▸ h1 0 i0 t ht
lemma memR (h : OHomV V F γ δ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : δ t ∈ V := by
  obtain ⟨H, -, h1, -, h2⟩ := h; exact h2 t ht ▸ h1 1 i1 t ht
lemma refl (h : OPath F γ) (hV : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ V) : OHomV V F γ γ :=
  ⟨_, h.const, fun _ _ => hV, fun _ _ => rfl, fun _ _ => rfl⟩
lemma mono (h : OHomV V F γ δ) (hV : V ⊆ V') : OHomV V' F γ δ := by
  obtain ⟨H, h1, h2, h3⟩ := h; exact ⟨H, h1, fun s hs t ht => hV (h2 s hs t ht), h3⟩
lemma congr (h : OHomV V F γ δ) (e : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = γ' t)
    (e' : ∀ t ∈ Ioo (0 : ℝ) 1, δ t = δ' t) : OHomV V F γ' δ' :=
  by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact
    ⟨H, h1, h2, fun t ht => (h3 t ht).trans (e t ht), fun t ht => (h4 t ht).trans (e' t ht)⟩
lemma symm (h : OHomV V F γ δ) : OHomV V F δ γ :=
  by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  have hm : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact
    ⟨_, h1.repar (ψ := fun s => 1 - s) (by fun_prop) hm, fun s hs => h2 _ (hm hs),
      fun t ht => by simp [h4 t ht], fun t ht => by simp [h3 t ht]⟩
lemma flip (h : OHomV V F γ δ) : OHomV V F (flip γ) (flip δ) :=
  by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact
    ⟨_, h1.flip, fun s hs t ht => h2 s hs _ (io ht), fun t ht => h3 _ (io ht), fun t ht =>
      h4 _ (io ht)⟩

/-- `V`-valued homotopies are the homotopies that avoid `F` inside `V`; composition -/
lemma trans (h : OHomV V F γ δ) (h' : OHomV V F δ ε) : OHomV V F γ ε :=
  by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  obtain ⟨K, k1, k2, k3, k4⟩ := h'
  have m1 : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → 2 * s ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith [hs.1], by linarith⟩
  have m2 : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ s → 2 * s - 1 ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith, by linarith [hs.2]⟩
  have key :
    ∀ (P : ℝ → ℂ → Prop),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, P t (H (s, t))) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, P t (K (s, t))) →
          ∀ s ∈ Icc (0 : ℝ) 1,
            ∀ t ∈ Ioo (0 : ℝ) 1,
              P t (if s ≤ 1 / 2 then H (2 * s, t) else K (2 * s - 1, t)) :=
    fun P p1 p2 s hs t ht => by
    split_ifs with h
    · exact p1 _ (m1 s hs h) t ht
    · exact p2 _ (m2 s hs (not_le.1 h).le) t ht
  refine
    ⟨fun q => if q.1 ≤ 1 / 2 then H (2 * q.1, q.2) else K (2 * q.1 - 1, q.2),
      ⟨?_, key (fun _ z => z ∉ F) h1.avoid k1.avoid, fun O hO hF => ?_, fun O hO hF => ?_⟩,
      key (fun _ z => z ∈ V) h2 k2, fun t ht => by simp [h3 t ht], fun t ht => ?_⟩
  · refine glue_on (k := fun q : ℝ × ℝ => q.1) continuous_fst ?_ ?_ ?_
    · exact h1.cont.comp (by fun_prop) fun q hq => ⟨m1 _ hq.1.1 hq.2, hq.1.2⟩
    · exact k1.cont.comp (by fun_prop) fun q hq => ⟨m2 _ hq.1.1 hq.2, hq.1.2⟩
    · rintro ⟨s, t⟩ hq (rfl : s = 1 / 2)
      have ht : t ∈ Ioo (0 : ℝ) 1 := hq.2
      norm_num; rw [h4 t ht, k3 t ht]
  · obtain ⟨d, a1, a2⟩ := h1.src O hO hF
    obtain ⟨d', b1, b2⟩ := k1.src O hO hF
    exact
      ⟨min d d', lt_min a1 b1,
        key (fun t z => t < min d d' → z ∈ O)
          (fun s hs t ht h => a2 s hs t ht (h.trans_le (min_le_left _ _)))
          fun s hs t ht h => b2 s hs t ht (h.trans_le (min_le_right _ _))⟩
  · obtain ⟨d, a1, a2⟩ := h1.tgt O hO hF
    obtain ⟨d', b1, b2⟩ := k1.tgt O hO hF
    exact
      ⟨min d d', lt_min a1 b1,
        key (fun t z => 1 - t < min d d' → z ∈ O)
          (fun s hs t ht h => a2 s hs t ht (h.trans_le (min_le_left _ _)))
          fun s hs t ht h => b2 s hs t ht (h.trans_le (min_le_right _ _))⟩
  · norm_num; exact k4 t ht

end OHomV

namespace Ident
variable {h k : ℂ → ℂ} {D 𝒦 U : Set ℂ} (X : Ident h k D 𝒦 U)
include X

lemma up_htp {H : ℝ × ℝ → ℂ} (hH : OHtp D H) : OHtp 𝒦 fun q => h (H q) :=
  by
  refine
      ⟨X.hc.comp hH.cont fun q hq => hH.avoid _ hq.1 _ hq.2, fun s hs t ht =>
        (X.hm (hH.avoid s hs t ht)).2, fun O hO hF => ?_, fun O hO hF => ?_⟩ <;>
    obtain ⟨O', o1, o2, o3⟩ := X.up O hO hF
  · obtain ⟨δ, d1, d2⟩ := hH.src O' o1 o2
    exact ⟨δ, d1, fun s hs t ht hd => o3 _ ⟨d2 s hs t ht hd, hH.avoid s hs t ht⟩⟩
  · obtain ⟨δ, d1, d2⟩ := hH.tgt O' o1 o2
    exact ⟨δ, d1, fun s hs t ht hd => o3 _ ⟨d2 s hs t ht hd, hH.avoid s hs t ht⟩⟩

lemma dn_htp {H : ℝ × ℝ → ℂ} (hH : OHtp 𝒦 H)
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ U) :
    OHtp D fun q => k (H q) :=
  by
  refine
      ⟨X.kc.comp hH.cont fun q hq => ⟨hU _ hq.1 _ hq.2, hH.avoid _ hq.1 _ hq.2⟩,
        fun s hs t ht => X.km ⟨hU s hs t ht, hH.avoid s hs t ht⟩, fun O hO hF => ?_,
        fun O hO hF => ?_⟩ <;>
    obtain ⟨O', o1, o2, o3⟩ := X.dn O hO hF
  · obtain ⟨δ, d1, d2⟩ := hH.src O' o1 o2
    exact
      ⟨δ, d1, fun s hs t ht hd =>
        o3 _ ⟨⟨d2 s hs t ht hd, hU s hs t ht⟩, hH.avoid s hs t ht⟩⟩
  · obtain ⟨δ, d1, d2⟩ := hH.tgt O' o1 o2
    exact
      ⟨δ, d1, fun s hs t ht hd =>
        o3 _ ⟨⟨d2 s hs t ht hd, hU s hs t ht⟩, hH.avoid s hs t ht⟩⟩

/--
**Transfer of homotopies**: homotopic arcs of `ℂ \ D` go to homotopic arcs of `U \ 𝒦` ... -/
theorem up_ohom {γ δ : ℝ → ℂ} (e : OHom D γ δ) :
    OHomV U 𝒦 (fun t => h (γ t)) fun t => h (δ t) :=
  by
  obtain ⟨H, h1, h2, h3⟩ := e
  exact
    ⟨_, X.up_htp h1, fun s hs t ht => (X.hm (h1.avoid s hs t ht)).1, fun t ht =>
      congrArg h (h2 t ht), fun t ht => congrArg h (h3 t ht)⟩

/-- ... and conversely. -/
theorem dn_ohom {γ δ : ℝ → ℂ} (e : OHomV U 𝒦 γ δ) : OHom D (fun t => k (γ t)) fun t => k (δ t) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := e
  exact ⟨_, X.dn_htp h1 h2, fun t ht => congrArg k (h3 t ht), fun t ht => congrArg k (h4 t ht)⟩

lemma dn_path {γ : ℝ → ℂ} (hγ : OPath 𝒦 γ) (hU : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U) :
    OPath D fun t => k (γ t) :=
  (X.dn_ohom (OHomV.refl hγ hU)).left
end Ident

/-- The outer end of `U` is one end. -/
def OneEnd (U : Set ℂ) : Prop :=
  ∀ C ⊆ U, IsCompact C → ∃ C' ⊆ U, IsCompact C' ∧ C ⊆ C' ∧ IsPreconnected (U \ C')

/--
**A marking identifies the ends.** A homeomorphism `h : ℂ \ D → U \ 𝒦` that takes `∞` to the outer
end of `U` identifies the ends at `D` with those at `𝒦`. The paper uses this
tacitly ("homeomorphisms are always understood to map the outer end to the outer end", after
Theorem 2.5).
-/
theorem ident_of_homeo {h : ℂ → ℂ} {D 𝒦 U : Set ℂ} (hU : IsOpen U) (hU1 : OneEnd U)
    (hD : IsCompact D) (h𝒦 : IsCompact 𝒦) (h𝒦U : 𝒦 ⊆ U) (H : HomeoOn h Dᶜ (U \ 𝒦))
    (ho : Outer h U) : ∃ k, Ident h k D 𝒦 U :=
  by
  classical
  obtain ⟨h1, h2, k, k1, k2, k3, k4⟩ := H
  have big : ∀ C ⊆ U, IsCompact C → ∃ R : ℝ, ∀ z, R < ‖z‖ → h z ∉ C := fun C hC hc =>
    by
    obtain ⟨R, hR⟩ :=
      (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
        (by rw [Metric.cobounded_eq_cocompact]; exact ho C hC hc)
    exact ⟨R, fun z hz => hR.2 (show R ≤ ‖z‖ from hz.le)⟩
  obtain ⟨R₀, hR₀⟩ := hD.isBounded.exists_norm_le
  refine
    ⟨k, h1, h2, k1, k2, fun z hz => k3 hz, fun w hw => k4 hw, fun O hO hF => ?_,
      fun O hO hF => ?_⟩
  · -- the outer region is not reached near `D`
    obtain ⟨C, c1, c2, c3⟩ := exists_compact_between h𝒦 hU h𝒦U
    obtain ⟨R₁, hR₁⟩ := big C c3 c1
    set R := max (max R₀ R₁) 0 + 1 with hR
    have r0 : R₀ < R := by linarith [le_max_left (max R₀ R₁) 0, le_max_left R₀ R₁]
    have r00 : 0 < R := by linarith [le_max_right (max R₀ R₁) 0]
    have hS : sphere (0 : ℂ) R ⊆ Dᶜ := fun z hz h => by
      have := hR₀ z h; rw [mem_sphere_zero_iff_norm.1 hz] at this; linarith
    obtain ⟨C', d1, d2, d3, d4⟩ :=
      hU1 (C ∪ h '' sphere 0 R)
        (union_subset c3 (by rintro _ ⟨z, hz, rfl⟩; exact (h2 (hS hz)).1))
        (c1.union ((isCompact_sphere _ _).image_of_continuousOn (h1.mono hS)))
    have h𝒦C : 𝒦 ⊆ C' := (c2.trans interior_subset).trans (subset_union_left.trans d3)
    have hsub : U \ C' ⊆ U \ 𝒦 := sdiff_subset_sdiff_right h𝒦C
    have hout : ∀ w ∈ U \ C', R < ‖k w‖ :=
      by
      obtain ⟨R₂, hR₂⟩ := big C' d1 d2
      have hz : ∃ z : ℂ, max R R₂ < ‖z‖ :=
        ⟨((max R R₂ + 1 : ℝ) : ℂ), by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_left R R₂])];
          linarith⟩
      obtain ⟨z, hz⟩ := hz
      have hzD : z ∉ D := fun h => by have := hR₀ z h; linarith [le_max_left R R₂]
      have hzm : h z ∈ U \ C' := ⟨(h2 hzD).1, hR₂ z ((le_max_right _ _).trans_lt hz)⟩
      have hpre : IsPreconnected (k '' (U \ C')) := d4.image k (k1.mono hsub)
      have hzR : (k '' (U \ C') ∩ {z : ℂ | R < ‖z‖}).Nonempty :=
        ⟨z, ⟨h z, hzm, k3 hzD⟩, (le_max_left _ _).trans_lt hz⟩
      have :=
        hpre.subset_left_of_subset_union (isOpen_lt continuous_const continuous_norm)
          (isOpen_lt continuous_norm continuous_const) (u := {z : ℂ | R < ‖z‖}) (v :=
          {z : ℂ | ‖z‖ < R})
          (Set.disjoint_left.2 fun z (h : R < ‖z‖) (h' : ‖z‖ < R) => lt_asymm h h') ?_ hzR
      · exact fun w hw => this (mem_image_of_mem k hw)
      · rintro _ ⟨w, hw, rfl⟩
        rcases lt_trichotomy (‖k w‖) R with h' | h' | h'
        · exact Or.inr h'
        · exact (hw.2 (d3 (Or.inr ⟨k w, mem_sphere_zero_iff_norm.2 h', k4 (hsub hw)⟩))).elim
        · exact Or.inl h'
    have hQ : IsCompact (k '' (C' \ O)) :=
      (d2.diff hO).image_of_continuousOn
        (k1.mono fun w hw => ⟨d1 hw.1, fun h => hw.2 (hF h)⟩)
    refine
      ⟨ball 0 R \ k '' (C' \ O), isOpen_ball.sdiff hQ.isClosed, fun z hz =>
        ⟨mem_ball_zero_iff.2 ((hR₀ z hz).trans_lt r0), ?_⟩, fun z hz => ?_⟩
    · rintro ⟨w, hw, rfl⟩; exact k2 ⟨d1 hw.1, fun h => hw.2 (hF h)⟩ hz
    · by_contra hzO
      have h3 : h z ∈ C' := by
        by_contra h4
        have := hout _ ⟨(h2 hz.2).1, h4⟩
        rw [k3 hz.2] at this
        exact lt_asymm this (mem_ball_zero_iff.1 hz.1.1)
      exact hz.1.2 ⟨h z, ⟨h3, hzO⟩, k3 hz.2⟩
  · obtain ⟨C, c1, c2, c3⟩ := exists_compact_between h𝒦 hU h𝒦U
    obtain ⟨R, hR⟩ := big C c3 c1
    have hsub : closedBall (0 : ℂ) R \ O ⊆ Dᶜ := fun z hz h => hz.2 (hF h)
    have hQ : IsCompact (h '' (closedBall 0 R \ O)) :=
      ((isCompact_closedBall _ _).diff hO).image_of_continuousOn (h1.mono hsub)
    refine
      ⟨interior C \ h '' (closedBall 0 R \ O), isOpen_interior.sdiff hQ.isClosed,
        fun w hw => ⟨c2 hw, ?_⟩, fun w hw => ?_⟩
    · rintro ⟨z, hz, rfl⟩; exact (h2 (hsub hz)).2 hw
    · by_contra hO'
      have hw' : w ∈ U \ 𝒦 := ⟨hw.1.2, hw.2⟩
      refine hw.1.1.2 ⟨k w, ⟨mem_closedBall_zero_iff.2 ?_, hO'⟩, k4 hw'⟩
      by_contra! h3
      exact hR _ h3 (by rw [k4 hw']; exact interior_subset hw.1.1.1)

/-- a homeomorphism `Φ : V → U` with `Φ(𝒦) = 𝒦`, applied backwards -/
theorem Ident.pull {h k : ℂ → ℂ} {D 𝒦 U V : Set ℂ} (X : Ident h k D 𝒦 U) {Φ g : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hKU : 𝒦 ⊆ U) (hKV : 𝒦 ⊆ V) (a1 : ContinuousOn Φ V)
    (a2 : MapsTo Φ V U) (a3 : ContinuousOn g U) (a4 : MapsTo g U V)
    (a5 : ∀ z ∈ V, g (Φ z) = z) (a6 : ∀ w ∈ U, Φ (g w) = w) (a7 : Φ '' 𝒦 = 𝒦) :
    Ident (fun z => g (h z)) (fun w => k (Φ w)) D 𝒦 V :=
  by
  have b1 : ∀ w ∈ U, g w ∈ 𝒦 → w ∈ 𝒦 := fun w hw h => by
    rw [← a6 w hw, ← a7]
    exact mem_image_of_mem _ h
  have b2 : ∀ z ∈ V, Φ z ∈ 𝒦 → z ∈ 𝒦 := fun z hz h =>
    by
    rw [← a7] at h; obtain ⟨y, hy, e⟩ := h
    rw [← a5 z hz, ← e, a5 y (hKV hy)]; exact hy
  have m : MapsTo Φ (V \ 𝒦) (U \ 𝒦) := fun z hz => ⟨a2 hz.1, fun h => hz.2 (b2 z hz.1 h)⟩
  refine
    ⟨a3.comp X.hc fun z hz => (X.hm hz).1, fun z hz =>
      ⟨a4 (X.hm hz).1, fun h => (X.hm hz).2 (b1 _ (X.hm hz).1 h)⟩,
      X.kc.comp (a1.mono sdiff_subset) m, fun z hz => X.km (m hz), fun z hz => by
      rw [a6 _ (X.hm hz).1, X.kh z hz], fun w hw => by rw [X.hk _ (m hw), a5 w hw.1],
      fun O hO hF => ?_, fun O hO hF => ?_⟩
  · obtain ⟨O', o1, o2, o3⟩ :=
      X.up (U ∩ g ⁻¹' O) (a3.isOpen_inter_preimage hU hO) fun w hw =>
        ⟨hKU hw, by
          obtain ⟨y, hy, rfl⟩ := a7.symm ▸ hw
          rw [mem_preimage, a5 y (hKV hy)]; exact hF hy⟩
    exact ⟨O', o1, o2, fun z hz => (o3 z hz).2⟩
  · obtain ⟨O', o1, o2, o3⟩ := X.dn O hO hF
    exact
      ⟨V ∩ Φ ⁻¹' O', a1.isOpen_inter_preimage hV o1, fun z hz =>
        ⟨hKV hz, o2 (a7 ▸ mem_image_of_mem Φ hz)⟩, fun w hw =>
        o3 _ ⟨⟨hw.1.1.2, a2 hw.1.2⟩, (m ⟨hw.1.2, hw.2⟩).2⟩⟩

/--
**Identifications lift through the coverings.** If `G ∘ h' = h ∘ Q`, with `Q, G` closed maps, then
`h'` identifies the ends too.
-/
theorem Ident.lift {h k h' : ℂ → ℂ} {D 𝒦 U : Set ℂ} (X : Ident h k D 𝒦 U) {Q G : ℂ → ℂ}
    (hQ : Continuous Q) (hG : Continuous G) (hQc : IsClosedMap Q) (hGc : IsClosedMap G)
    (H : HomeoOn h' (Q ⁻¹' D)ᶜ (G ⁻¹' U \ G ⁻¹' 𝒦))
    (e : ∀ z ∈ (Q ⁻¹' D)ᶜ, G (h' z) = h (Q z)) :
    ∃ k',
      Ident h' k' (Q ⁻¹' D) (G ⁻¹' 𝒦) (G ⁻¹' U) ∧
        ∀ w ∈ G ⁻¹' U \ G ⁻¹' 𝒦, Q (k' w) = k (G w) :=
  by
  classical
  obtain ⟨h1, h2, k', k1, k2, k3, k4⟩ := H
  have ek : ∀ w ∈ G ⁻¹' U \ G ⁻¹' 𝒦, Q (k' w) = k (G w) := fun w hw => by
    rw [← X.kh (Q (k' w)) (k2 hw), ← e _ (k2 hw), k4 hw]
  have small :
    ∀ {Q : ℂ → ℂ} {D O : Set ℂ},
      IsClosedMap Q → IsOpen O → Q ⁻¹' D ⊆ O → ∃ W, IsOpen W ∧ D ⊆ W ∧ Q ⁻¹' W ⊆ O :=
    fun {Q D O} hQ hO h =>
    ⟨(Q '' Oᶜ)ᶜ, (hQ _ hO.isClosed_compl).isOpen_compl, fun w hw => by
      rintro ⟨z, hz, rfl⟩
      exact hz (h hw), fun z hz => by by_contra h; exact hz ⟨z, h, rfl⟩⟩
  refine
    ⟨k',
      ⟨h1, h2, k1, k2, fun z hz => k3 hz, fun w hw => k4 hw, fun O hO hF => ?_,
        fun O hO hF => ?_⟩,
      ek⟩
  · obtain ⟨W, w1, w2, w3⟩ := small hGc hO hF
    obtain ⟨O', o1, o2, o3⟩ := X.up W w1 w2
    exact
      ⟨Q ⁻¹' O', o1.preimage hQ, preimage_mono o2, fun z hz =>
        w3 (by rw [mem_preimage, e z hz.2]; exact o3 _ ⟨hz.1, hz.2⟩)⟩
  · obtain ⟨W, w1, w2, w3⟩ := small hQc hO hF
    obtain ⟨O', o1, o2, o3⟩ := X.dn W w1 w2
    exact
      ⟨G ⁻¹' O', o1.preimage hG, preimage_mono o2, fun w hw =>
        w3 (by rw [mem_preimage, ek w ⟨hw.1.2, hw.2⟩]; exact o3 _ ⟨⟨hw.1.1, hw.1.2⟩, hw.2⟩)⟩

end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval Metric

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp Sys Kahn)
open _root_.MLC.Height (basin cyc HomeoOn Outer Htpy)
open _root_.MLC.Annul (FreeHtpy Ext)
open _root_.MLC.ArmLoop (wind)
open Complex (exp)

/-! ## 9. Which end goes where -/

/-- `φ, Θ` are exterior coordinates of `E`: `ℂ \ E` looks like `{|w| > 1}`. -/
structure Ann (E : Set ℂ) (φ Θ : ℂ → ℂ) : Prop where
  φc : ContinuousOn φ {w | 1 < ‖w‖}
  φn : ∀ w : ℂ, 1 < ‖w‖ → φ w ∉ E
  Θc : ContinuousOn Θ Eᶜ
  Θn : ∀ u ∉ E, 1 < ‖Θ u‖
  Θφ : ∀ w : ℂ, 1 < ‖w‖ → Θ (φ w) = w
  φΘ : ∀ u ∉ E, φ (Θ u) = u
  thin : ∀ O, IsOpen O → E ⊆ O → ∃ ρ > 1, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < ρ → φ w ∈ O
  nbhd : ∀ ρ > (1 : ℝ), ∃ O, IsOpen O ∧ E ⊆ O ∧ ∀ u ∈ O \ E, ‖Θ u‖ < ρ

lemma ann_of_ext {K : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ) : Ann K φ Θ :=
  by
  classical
  refine
    ⟨X.φ_diff.continuousOn, X.φ_notMem, X.Θ_contOn, X.Θ_norm, X.Θ_φ, X.φ_Θ, fun O hO hF =>
      ?_, fun ρ hρ => ?_⟩
  · -- points of a compact part of `ℂ \ O` have exterior radius bounded below
    obtain ⟨R, hR⟩ :=
      (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
        ((tendsto_norm_cobounded_atTop.comp X.Θ_inf).eventually
          (eventually_ge_atTop (2 : ℝ)))
    have hQ : IsCompact (closedBall (0 : ℂ) R \ O) := (isCompact_closedBall _ _).diff hO
    have hsub : closedBall (0 : ℂ) R \ O ⊆ Kᶜ := fun z hz h => hz.2 (hF h)
    obtain ⟨m, hm, hm'⟩ : ∃ m > (1 : ℝ), ∀ z ∈ closedBall (0 : ℂ) R \ O, m ≤ ‖Θ z‖ :=
      by
      rcases (closedBall (0 : ℂ) R \ O).eq_empty_or_nonempty with h | h
      · exact ⟨2, one_lt_two, fun z hz => by rw [h] at hz; exact hz.elim⟩
      · obtain ⟨u, hu, hmin⟩ := hQ.exists_isMinOn h (X.Θ_contOn.mono hsub).norm
        exact ⟨_, X.Θ_norm u (hsub hu), fun z hz => hmin hz⟩
    refine ⟨min m 2, lt_min hm one_lt_two, fun w h1 h2 => ?_⟩
    by_contra h
    rcases le_or_gt (‖φ w‖) R with h3 | h3
    · have := hm' _ ⟨mem_closedBall_zero_iff.2 h3, h⟩
      rw [X.Θ_φ w h1] at this; exact absurd (h2.trans_le (min_le_left _ _)) (not_lt.2 this)
    · have : 2 ≤ ‖Θ (φ w)‖ := hR.2 (show R ≤ ‖φ w‖ from h3.le)
      rw [X.Θ_φ w h1] at this; exact absurd (h2.trans_le (min_le_right _ _)) (not_lt.2 this)
  · refine
      ⟨{u | u ∈ K ∨ ‖Θ u‖ < ρ}, ?_, fun u hu => Or.inl hu, fun u hu =>
        hu.1.resolve_left hu.2⟩
        -- the complement is the image of `{|w| ≥ ρ}`
    rw [← isClosed_compl_iff]
    have e : {u | u ∈ K ∨ ‖Θ u‖ < ρ}ᶜ = {u | u ∉ K ∧ ρ ≤ ‖Θ u‖} := by ext u; simp
    rw [e, ← isSeqClosed_iff_isClosed]
    intro x y hx hxy
    have hΘb : ∃ R, ∀ n, ‖Θ (x n)‖ ≤ R :=
      by
      obtain ⟨M, hM⟩ :=
        (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
          ((tendsto_norm_cobounded_atTop.comp X.φ_inf).eventually
            (eventually_ge_atTop (‖y‖ + 1)))
      obtain ⟨N, hN⟩ :=
        eventually_atTop.1 (hxy.norm.eventually (gt_mem_nhds (lt_add_one ‖y‖)))
      obtain ⟨M', hM'⟩ := ((finite_Iio N).image fun n => ‖Θ (x n)‖).bddAbove
      refine ⟨max M M', fun n => ?_⟩
      rcases lt_or_ge n N with h | h
      · exact (hM' ⟨n, h, rfl⟩).trans (le_max_right _ _)
      · by_contra! h3
        have : ‖y‖ + 1 ≤ ‖φ (Θ (x n))‖ :=
          hM.2 (show M ≤ ‖Θ (x n)‖ from ((le_max_left _ _).trans_lt h3).le)
        rw [X.φ_Θ _ (hx n).1] at this; exact absurd (hN n h) (not_lt.2 this)
    obtain ⟨R, hR⟩ := hΘb
    obtain ⟨w, -, ψ, hψ, hw⟩ :=
      (isCompact_closedBall (0 : ℂ) R).tendsto_subseq fun n =>
        mem_closedBall_zero_iff.2 (hR n)
    have hwρ : ρ ≤ ‖w‖ := ge_of_tendsto hw.norm (Eventually.of_forall fun n => (hx (ψ n)).2)
    have hw1 : 1 < ‖w‖ := lt_of_lt_of_le hρ hwρ
    have h4 : Tendsto (fun n => φ (Θ (x (ψ n)))) atTop (𝓝 (φ w)) :=
      ((X.φ_diff.continuousOn.continuousAt
              (Annul.Ext.isOpen_ext.mem_nhds hw1)).tendsto).comp
        hw
    have h5 : y = φ w :=
      tendsto_nhds_unique (hxy.comp hψ.tendsto_atTop) (h4.congr fun n => X.φ_Θ _ (hx _).1)
    rw [h5]; exact ⟨X.φ_notMem w hw1, by rw [X.Θ_φ w hw1]; exact hwρ⟩

lemma ann_of_chart {ι : Type} {D : ι → Set ℂ} {g : ι → ℂ ≃ₜ ℂ} (Δ : Disks D g) (i : ι) :
    Ann (D i) (g i) (g i).symm :=
  by
  have hn : ∀ u, u ∉ D i ↔ 1 < ‖(g i).symm u‖ := fun u => by rw [Δ.mem_iff, not_le]
  refine
    ⟨(g i).continuous.continuousOn, fun w hw => (hn _).2 (by simpa using hw),
      (g i).symm.continuous.continuousOn, fun u hu => (hn u).1 hu, fun w _ => by simp,
      fun u _ => by simp, fun O hO hF => ?_, fun ρ hρ =>
      ⟨(g i).symm ⁻¹' ball 0 ρ, isOpen_ball.preimage (g i).symm.continuous, fun u hu => ?_,
        fun u hu => by simpa using hu.1⟩⟩
  · obtain ⟨δ, h1, h2⟩ := Δ.thin i hO hF
    exact ⟨1 + δ, by linarith, fun w _ hw => h2 _ (by simpa using hw.le)⟩
  · have := (Δ.mem_iff.1 hu).trans_lt hρ; simpa using this

/-- the ring of radius `ρ` -/
def ring (ρ : ℝ) : Set ℂ := {w | 1 < ‖w‖ ∧ ‖w‖ < ρ}

lemma ring_conn (ρ : ℝ) : IsPreconnected (ring ρ) :=
  by
  rcases le_or_gt ρ 1 with h | h
  · have : ring ρ = ∅ :=
      eq_empty_of_forall_notMem fun w hw => by have := hw.1.trans hw.2; linarith
    rw [this]; exact isPreconnected_empty
  have : ring ρ = exp '' {z | z.re ∈ Ioo 0 (Real.log ρ)} :=
    by
    ext w; constructor
    · intro hw
      have h0 : w ≠ 0 := fun h => by have := hw.1; rw [h] at this; norm_num at this
      refine ⟨Complex.log w, ?_, Complex.exp_log h0⟩
      rw [mem_ofPred_eq, Complex.log_re]
      exact ⟨Real.log_pos hw.1, Real.log_lt_log (norm_pos_iff.2 h0) hw.2⟩
    · rintro ⟨z, hz, rfl⟩
      exact
        ⟨by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hz.1, by
          rw [Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt (by linarith)).1 hz.2⟩
  rw [this]
  have hc : Convex ℝ {z : ℂ | z.re ∈ Ioo 0 (Real.log ρ)} :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)
  exact hc.isPreconnected.image _ Complex.continuous_exp.continuousOn

/-- the circle through `w₀` -/
def circ (w₀ : ℂ) (t : ℝ) : ℂ := w₀ * exp (t * (2 * Real.pi * Complex.I))

lemma circ_cont (w₀ : ℂ) : Continuous (circ w₀) :=
  continuous_const.mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
lemma circ_norm (w₀ : ℂ) (t : ℝ) : ‖circ w₀ t‖ = ‖w₀‖ := by
  rw [circ, norm_mul, Complex.norm_exp]; simp
lemma circ_zero (w₀ : ℂ) : circ w₀ 0 = w₀ := by simp [circ]
lemma circ_closed (w₀ : ℂ) : circ w₀ 0 = circ w₀ 1 := by
  rw [circ_zero, circ]; simp [Complex.exp_two_pi_mul_I]
lemma circ_wind {w₀ : ℂ} (h : w₀ ≠ 0) : wind (circ w₀) 0 = 1 :=
  by
  have h1 :=
    _root_.MLC.ArmLoop.wind_eq (J := circ w₀) (q := 0) (L := fun t : ℝ =>
      Complex.log w₀ + t * (2 * Real.pi * Complex.I)) (by fun_prop) fun t _ => by
      rw [Complex.exp_add, Complex.exp_log h, sub_zero]; rfl
  have h2 :
    (2 * Real.pi * Complex.I : ℂ) * wind (circ w₀) 0 = 2 * Real.pi * Complex.I * 1 := by
    rw [← h1]; push_cast; ring
  exact mul_left_cancel₀ Complex.two_pi_I_ne_zero h2

lemma wind_const' {c : ℂ} (hc : c ≠ 0) : wind (fun _ => c) 0 = 0 :=
  by
  have h1 :=
    _root_.MLC.ArmLoop.wind_eq (J := fun _ => c) (q := 0) (L := fun _ : ℝ => Complex.log c)
      (by fun_prop) fun t _ => by rw [Complex.exp_log hc, sub_zero]
  rw [sub_self] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left Complex.two_pi_I_ne_zero

lemma FreeHtpy.mapOn {Y Y' : Set ℂ} {a b : ℝ → ℂ} (h : FreeHtpy Y a b) {q : ℂ → ℂ}
    (hq : ContinuousOn q Y) (hm : MapsTo q Y Y') :
    FreeHtpy Y' (fun t => q (a t)) fun t => q (b t) :=
  by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  exact
    ⟨fun z => q (H z), hq.comp h1 h2, hm.comp h2, fun t ht => by simp only [h3 t ht],
      fun t ht => by simp only [h4 t ht], fun s hs => by simp only [h5 s hs]⟩

namespace Ann
variable {E : Set ℂ} {φ Θ : ℂ → ℂ} (A : Ann E φ Θ)
include A

lemma ne0 {u : ℂ} (hu : u ∉ E) : Θ u ≠ 0 := fun h => by have := A.Θn u hu; rw [h] at this; norm_num
  at this

/-- the degree of a loop around `E` -/
lemma deg_eq {a b : ℝ → ℂ} (h : FreeHtpy Eᶜ a b) :
    wind (fun t => Θ (a t)) 0 = wind (fun t => Θ (b t)) 0 :=
  Annul.FreeHtpy.wind_eq (FreeHtpy.mapOn h A.Θc (Y' := {0}ᶜ) fun _ hu => A.ne0 hu) fun h =>
    h rfl

/-- a loop of degree `0` in a ring contracts in the ring -/
lemma null {a : ℝ → ℂ} {ρ : ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ φ '' ring ρ) (h0 : wind (fun t => Θ (a t)) 0 = 0) :
    ∃ y ∈ φ '' ring ρ, FreeHtpy (φ '' ring ρ) a fun _ => y :=
  by
  have hE : ∀ t ∈ Icc (0 : ℝ) 1, a t ∉ E := fun t ht => by
    obtain ⟨w, hw, e⟩ := hr t ht
    exact e ▸ A.φn w hw.1
  have hΘ : ∀ t ∈ Icc (0 : ℝ) 1, Θ (a t) ∈ ring ρ := fun t ht => by
    obtain ⟨w, hw, e⟩ := hr t ht; rw [← e, A.Θφ w hw.1]; exact hw
  obtain ⟨L, l1, l2⟩ :=
    _root_.MLC.ArmLoop.exists_log_path (J := fun t => Θ (a t)) (q := 0) (A.Θc.comp ha hE)
      fun t ht => A.ne0 (hE t ht)
  have l3 := _root_.MLC.ArmLoop.wind_eq l1 l2
  rw [h0, mul_zero, sub_eq_zero] at l3
  simp only [sub_zero] at l2
  have hS : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ exp ⁻¹' ring ρ := fun t ht => by
    rw [mem_preimage, l2 t ht]; exact hΘ t ht
  have hconv : Convex ℝ (exp ⁻¹' ring ρ) :=
    by
    have : exp ⁻¹' ring ρ = Complex.reLm ⁻¹' {x : ℝ | 1 < Real.exp x ∧ Real.exp x < ρ} := by
      ext z; simp only [ring, mem_preimage, mem_ofPred_eq, Complex.norm_exp]; rfl
    rw [this]
    have ho : OrdConnected {x : ℝ | 1 < Real.exp x ∧ Real.exp x < ρ} :=
      ⟨fun x hx y hy z hz =>
        ⟨lt_of_lt_of_le hx.1 (Real.exp_le_exp.2 hz.1),
          lt_of_le_of_lt (Real.exp_le_exp.2 hz.2) hy.2⟩⟩
    exact ho.convex.linear_preimage _
  have hm :
    ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1,
      ((1 - z.re : ℝ) : ℂ) * L z.im + ((z.re : ℝ) : ℂ) * L 0 ∈ exp ⁻¹' ring ρ :=
    fun z hz =>
    by
    have := hconv (hS _ hz.2) (hS 0 i0) (sub_nonneg.2 hz.1.2) hz.1.1 (by ring)
    simpa only [Complex.real_smul] using this
  refine
    ⟨a 0, hr 0 i0, fun z =>
      φ (exp (((1 - z.re : ℝ) : ℂ) * L z.im + ((z.re : ℝ) : ℂ) * L 0)), ?_, fun z hz =>
      mem_image_of_mem _ (hm z hz), fun t ht => ?_, fun t _ => ?_, fun s _ => ?_⟩
  · refine
      A.φc.comp
        (Complex.continuous_exp.comp_continuousOn
          (ContinuousOn.add
            (ContinuousOn.mul (by fun_prop)
              (l1.comp Complex.continuous_im.continuousOn fun z hz => hz.2))
            (by fun_prop)))
        fun z hz => (hm z hz).1
  · simp [l2 t ht, A.φΘ _ (hE t ht)]
  · simp [l2 0 i0, A.φΘ _ (hE 0 i0)]
  · simp [l3]

/-- a loop of degree not `0` keeps this property under an embedding `h` with inverse `k` -/
lemma push_deg {E' : Set ℂ} {φ' Θ' : ℂ → ℂ} (A' : Ann E' φ' Θ') {h k : ℂ → ℂ} {ρ : ℝ}
    {a : ℝ → ℂ} (ha : ContinuousOn (fun t => h (a t)) (Icc 0 1))
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, h (a t) ∈ φ' '' ring ρ) (kc : ContinuousOn k (φ' '' ring ρ))
    (km : MapsTo k (φ' '' ring ρ) Eᶜ) (kh : ∀ t, k (h (a t)) = a t)
    (hd : wind (fun t => Θ (a t)) 0 ≠ 0) : wind (fun t => Θ' (h (a t))) 0 ≠ 0 := fun h0 =>
  by
  obtain ⟨y, hy, H⟩ := A'.null ha hr h0
  have := A.deg_eq (FreeHtpy.mapOn H kc km)
  simp only [kh] at this
  exact hd (this.trans (wind_const' (A.ne0 (km hy))))

/-- a loop in a cell that avoids `E` has degree `0` -/
lemma cell_deg {Q : Set ℂ} (hQ : Surf.Cell Q) (hd : Disjoint Q E) {a : ℝ → ℂ}
    (ha : ContinuousOn a (Icc 0 1)) (haQ : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Q) (h01 : a 0 = a 1) :
    wind (fun t => Θ (a t)) 0 = 0 :=
  by
  obtain ⟨β, h1, h2⟩ := hQ
  let e := h1.toOpenPartialHomeomorph β
  have he : ∀ z, e z = β z := fun z => rfl
  have ht : e.target = Q := by rw [← h2]; exact IsOpenEmbedding.toOpenPartialHomeomorph_target _ h1
  have hs : e.source = univ := IsOpenEmbedding.toOpenPartialHomeomorph_source _ h1
  have hr : ∀ x ∈ Q, β (e.symm x) = x := fun x hx => e.right_inv (ht ▸ hx)
  have H : FreeHtpy Q a fun _ => β 0 :=
    by
    refine
      ⟨fun z => β (((1 - z.re : ℝ) : ℂ) * e.symm (a z.im)), ?_, fun z _ =>
        h2 ▸ mem_range_self _, fun t ht => ?_, fun t _ => ?_, fun s _ => ?_⟩
    · exact
        h1.continuous.comp_continuousOn
          (ContinuousOn.mul (by fun_prop)
            ((ht ▸ e.continuousOn_symm).comp
              (ha.comp Complex.continuous_im.continuousOn fun z hz => hz.2) fun z hz =>
              haQ _ hz.2))
    · simp [hr _ (haQ t ht)]
    · simp
    · simp [h01]
  have h3 :=
    A.deg_eq
      (FreeHtpy.mapOn H continuousOn_id (Y' := Eᶜ) fun x hx => Set.disjoint_left.1 hd hx)
  exact
    h3.trans (wind_const' (A.ne0 fun h => Set.disjoint_left.1 hd (h2 ▸ mem_range_self 0) h))

/-- the circle `φ(|w| = |w₀|)` has degree `1` -/
lemma circ_deg {w₀ : ℂ} (h : 1 < ‖w₀‖) : wind (fun t => Θ (φ (circ w₀ t))) 0 = 1 := by
  have : (fun t => Θ (φ (circ w₀ t))) = circ w₀ := funext fun t => A.Θφ _ (by rwa [circ_norm])
  rw [this]; exact circ_wind fun h' => by rw [h'] at h; norm_num at h

end Ann

/-- `h` sends the end of `ℂ \ E` at `E` to the ends at `F`. -/
def EndTo (h : ℂ → ℂ) (E F : Set ℂ) : Prop :=
  ∀ O, IsOpen O → F ⊆ O → ∃ O', IsOpen O' ∧ E ⊆ O' ∧ ∀ z ∈ O' \ E, h z ∈ O

/-- An end goes to one end: the ends of the target are separated by the components of `G`. -/
lemma exists_end {h k : ℂ → ℂ} {D B U E G : Set ℂ} (X : Ident h k D B U) {φ Θ : ℂ → ℂ}
    (A : Ann E φ Θ) (hED : E ⊆ D) (hiso : ∃ O, IsOpen O ∧ E ⊆ O ∧ O ∩ D ⊆ E) (hG : IsOpen G)
    (hBG : B ⊆ G) :
    ∃ y ∈ G, (∃ ρ > 1, ∀ w ∈ ring ρ, φ w ∉ D ∧ h (φ w) ∈ connectedComponentIn G y)
        ∧ EndTo h E (B ∩ connectedComponentIn G y) := by
  classical
  obtain ⟨O₀, o1, o2, o3⟩ := hiso
  -- small rings lie outside `D` and go into a given neighborhood of `B`
  have key : ∀ O, IsOpen O → B ⊆ O → ∃ ρ > 1, ∀ w ∈ ring ρ, φ w ∉ D ∧ h (φ w) ∈ O :=
      fun O hO hF => by
    obtain ⟨O', a1, a2, a3⟩ := X.up O hO hF
    obtain ⟨ρ, r1, r2⟩ := A.thin (O₀ ∩ O') (o1.inter a1) (subset_inter o2 (hED.trans a2))
    refine ⟨ρ, r1, fun w hw => ?_⟩
    have h1 := r2 w hw.1 hw.2
    have h2 : φ w ∉ D := fun h => A.φn w hw.1 (o3 ⟨h1.1, h⟩)
    exact ⟨h2, a3 _ ⟨h1.2, h2⟩⟩
  obtain ⟨ρ, r1, r2⟩ := key G hG hBG
  obtain ⟨w₁, hw₁⟩ : (ring ρ).Nonempty := ⟨(((1 + ρ) / 2 : ℝ) : ℂ), by
    constructor <;> rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] <;> linarith⟩
  set y := h (φ w₁)
  have hy : y ∈ G := (r2 w₁ hw₁).2
  have hin : ∀ w ∈ ring ρ, h (φ w) ∈ connectedComponentIn G y := fun w hw => by
    have hc : IsPreconnected ((fun w => h (φ w)) '' ring ρ) := (ring_conn ρ).image _ (X.hc.comp
        (A.φc.mono fun w hw => hw.1) fun w hw => (r2 w hw).1)
    exact hc.subset_connectedComponentIn ⟨w₁, hw₁, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact (r2 w
        hw).2) ⟨w, hw, rfl⟩
  refine ⟨y, hy, ⟨ρ, r1, fun w hw => ⟨(r2 w hw).1, hin w hw⟩⟩, fun O hO hF => ?_⟩
  set Q := connectedComponentIn G y
  have hQ : IsOpen Q := hG.connectedComponentIn
  have hrest : IsOpen (G \ Q) := by
    have : G \ Q = ⋃ x ∈ G \ Q, connectedComponentIn G x := by
      ext z; simp only [mem_iUnion, exists_prop]
      constructor
      · exact fun hz => ⟨z, hz, mem_connectedComponentIn hz.1⟩
      · rintro ⟨x, hx, hz⟩
        refine ⟨connectedComponentIn_subset _ _ hz, fun h => hx.2 ?_⟩
        have e1 := connectedComponentIn_eq hz
        have e2 := connectedComponentIn_eq h
        change x ∈ connectedComponentIn G y
        rw [e2, ← e1]; exact mem_connectedComponentIn hx.1
    rw [this]; exact isOpen_biUnion fun x _ => hG.connectedComponentIn
  obtain ⟨ρ', r3, r4⟩ := key ((O ∩ Q) ∪ (G \ Q)) ((hO.inter hQ).union hrest) fun z hz => by
    by_cases h : z ∈ Q
    · exact Or.inl ⟨hF ⟨hz, h⟩, h⟩
    · exact Or.inr ⟨hBG hz, h⟩
  obtain ⟨O', a1, a2, a3⟩ := A.nbhd (min ρ ρ') (lt_min r1 r3)
  refine ⟨O', a1, a2, fun z hz => ?_⟩
  have hw : ‖Θ z‖ < min ρ ρ' := a3 z hz
  have h1 : Θ z ∈ ring ρ := ⟨A.Θn z hz.2, hw.trans_le (min_le_left _ _)⟩
  have h2 : Θ z ∈ ring ρ' := ⟨A.Θn z hz.2, hw.trans_le (min_le_right _ _)⟩
  have h3 := hin _ h1
  have h4 := (r4 _ h2).2
  rw [A.φΘ z hz.2] at h3 h4
  exact (h4.resolve_right fun h => h.2 h3).1

/-- the loops around `E` go to loops of degree not `0` around the end they go to -/
lemma end_deg {h k : ℂ → ℂ} {D B U E K : Set ℂ} (X : Ident h k D B U) {φ Θ φ' Θ' : ℂ → ℂ}
    (A : Ann E φ Θ) (A' : Ann K φ' Θ') (hED : E ⊆ D) (hKB : K ⊆ B)
    (hiso : ∃ O, IsOpen O ∧ E ⊆ O ∧ O ∩ D ⊆ E)
    (hiso' : ∃ O, IsOpen O ∧ K ⊆ O ∧ O ∩ B ⊆ K ∧ O ⊆ U) (he : EndTo h E K) :
    ∃ ρ > 1, ∀ w₀ ∈ ring ρ, wind (fun t => Θ' (h (φ (circ w₀ t)))) 0 ≠ 0 :=
  by
  obtain ⟨O₀, o1, o2, o3⟩ := hiso
  obtain ⟨O₁, p1, p2, p3, p4⟩ := hiso'
  obtain ⟨ρ', q1, q2⟩ := A'.thin O₁ p1 p2
  have hsub : φ' '' ring ρ' ⊆ U \ B :=
    by
    rintro _ ⟨w, hw, rfl⟩
    have := q2 w hw.1 hw.2
    exact ⟨p4 this, fun h => A'.φn w hw.1 (p3 ⟨this, h⟩)⟩
  obtain ⟨O₂, s1, s2, s3⟩ := A'.nbhd ρ' q1
  obtain ⟨O₃, u1, u2, u3⟩ := he (O₁ ∩ O₂) (p1.inter s1) (subset_inter p2 s2)
  obtain ⟨ρ, r1, r2⟩ := A.thin (O₀ ∩ O₃) (o1.inter u1) (subset_inter o2 u2)
  refine ⟨ρ, r1, fun w₀ hw₀ => ?_⟩
  have hc : ∀ t, 1 < ‖circ w₀ t‖ := fun t => by rw [circ_norm]; exact hw₀.1
  have hO : ∀ t, φ (circ w₀ t) ∈ O₀ ∩ O₃ := fun t =>
    r2 _ (hc t) (by rw [circ_norm]; exact hw₀.2)
  have hD : ∀ t, φ (circ w₀ t) ∉ D := fun t h => A.φn _ (hc t) (o3 ⟨(hO t).1, h⟩)
  have hR : ∀ t, h (φ (circ w₀ t)) ∈ φ' '' ring ρ' := fun t =>
    by
    have h1 := u3 _ ⟨(hO t).2, A.φn _ (hc t)⟩
    have h2 : h (φ (circ w₀ t)) ∉ K := fun h => (X.hm (hD t)).2 (hKB h)
    exact ⟨_, ⟨A'.Θn _ h2, s3 _ ⟨h1.2, h2⟩⟩, A'.φΘ _ h2⟩
  have ha : ContinuousOn (fun t => φ (circ w₀ t)) (Icc 0 1) :=
    A.φc.comp (circ_cont w₀).continuousOn fun t _ => hc t
  refine
    A.push_deg A' (X.hc.comp ha fun t _ => hD t) (fun t _ => hR t) (X.kc.mono hsub)
      (fun w hw h => ?_) (fun t => X.kh _ (hD t)) ?_
  · exact X.km (hsub hw) (hED h)
  · rw [A.circ_deg hw₀.1]; exact one_ne_zero

end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval Metric

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp Sys Kahn)
open _root_.MLC.Height (basin cyc HomeoOn Outer Htpy)
open _root_.MLC.Annul (FreeHtpy Ext)
open _root_.MLC.ArmLoop (wind)

/--
A double cover of the plane with a cycle of continua, disk neighborhoods of these and exterior
coordinates: `P` with the `D_i`, and `F` with the `K_i`.
-/
structure Side (F : ℂ → ℂ) (x₀ : ℂ) {p : ℕ} (K W : ZMod p → Set ℂ) (φ Θ : ZMod p → ℂ → ℂ) :
    Prop where
  B : Surf.Dbl F x₀
  C : Surf.Cyc F x₀ K
  N : Surf.Nbds K W
  A : ∀ i, Ann (K i) (φ i) (Θ i)

namespace Side
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K W : ZMod p → Set ℂ} {φ Θ : ZMod p → ℂ → ℂ}
  (Y : Side F x₀ K W φ Θ)
include Y

lemma sub_Tn (n : ℕ) (i : ZMod p) : K i ⊆ Surf.Tn F K n := fun _ hz =>
  mem_iUnion.2 ⟨_, Y.C.maps_iter hz n⟩

/-- `K_i` is isolated in `F^{-n}(𝒦)` -/
lemma iso (n : ℕ) (i : ZMod p) : ∃ O, IsOpen O ∧ K i ⊆ O ∧ O ∩ Surf.Tn F K n ⊆ K i :=
  by
  classical
  obtain ⟨z, hz⟩ := (Y.C.conn i).nonempty
  have h := Surf.prim_aux Y.B Y.C Y.N n i z hz
  exact
    ⟨_, (Surf.level Y.B Y.C Y.N _ n z (Y.N.sub _ (Y.C.maps_iter hz n))).1.isOpen,
      h ▸ inter_subset_left, h.subset⟩

omit Y in
/-- the neighborhood `F^{-n}(⋃ W_i)` of `F^{-n}(𝒦)` -/
def GG (F : ℂ → ℂ) {p : ℕ} (W : ZMod p → Set ℂ) (n : ℕ) : Set ℂ := F^[n] ⁻¹' ⋃ i, W i

lemma GG_open (n : ℕ) : IsOpen (GG F W n) :=
  (isOpen_iUnion fun i => (Y.N.cell i).isOpen).preimage (Y.B.cont.iterate n)
lemma sub_GG (n : ℕ) : Surf.Tn F K n ⊆ GG F W n := preimage_mono (iUnion_mono Y.N.sub)

lemma comp_GG (n : ℕ) {i : ZMod p} {y : ℂ} (hy : F^[n] y ∈ W i) :
    connectedComponentIn (GG F W n) y = connectedComponentIn (F^[n] ⁻¹' W i) y :=
  by
  refine
    Subset.antisymm ?_ (connectedComponentIn_mono _ (preimage_mono (subset_iUnion W i)))
  have hy' : y ∈ GG F W n := mem_iUnion.2 ⟨i, hy⟩
  refine
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hy') ?_
  have h1 : IsPreconnected (F^[n] '' connectedComponentIn (GG F W n) y) :=
    isPreconnected_connectedComponentIn.image _ (Y.B.cont.iterate n).continuousOn
  have h3 : (F^[n] '' connectedComponentIn (GG F W n) y ∩ W i).Nonempty :=
    ⟨_, ⟨y, mem_connectedComponentIn hy', rfl⟩, hy⟩
  have h2 :=
    h1.subset_left_of_subset_union (Y.N.cell i).isOpen
      (isOpen_biUnion (s := {j | j ≠ i}) fun j _ => (Y.N.cell j).isOpen)
      (disjoint_iUnion₂_right.2 fun j hj => Y.N.disj i j (Ne.symm hj))
      (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset (GG F W n) y hz)
        by_cases h : j = i
        · exact Or.inl (h ▸ hj)
        · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩))
      h3
  exact image_subset_iff.1 h2

lemma cell_GG (n : ℕ) {y : ℂ} (hy : y ∈ GG F W n) :
    Surf.Cell (connectedComponentIn (GG F W n) y) :=
  by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  rw [Y.comp_GG n hi]; exact (Surf.level Y.B Y.C Y.N i n y hi).1

lemma prim_GG (n : ℕ) {j : ZMod p} {z : ℂ} (hz : z ∈ K j) :
    Surf.Tn F K n ∩ connectedComponentIn (GG F W n) z = K j :=
  by
  rw [Y.comp_GG n (Y.N.sub _ (Y.C.maps_iter hz n)), inter_comm]
  exact Surf.prim_aux Y.B Y.C Y.N n j z hz

omit Y in
lemma Tn0 : Surf.Tn F K 0 = ⋃ i, K i := rfl

/-- a neighborhood of `K_i` inside `U` that meets no other component -/
lemma iso' {U : Set ℂ} (hW : ∀ i, W i ⊆ U) (i : ZMod p) :
    ∃ O, IsOpen O ∧ K i ⊆ O ∧ O ∩ (⋃ j, K j) ⊆ K i ∧ O ⊆ U :=
  by
  obtain ⟨O, h1, h2, h3⟩ := Y.iso 0 i
  exact
    ⟨O ∩ W i, h1.inter (Y.N.cell i).isOpen, subset_inter h2 (Y.N.sub i), fun z hz =>
      h3 ⟨hz.1.1, hz.2⟩, inter_subset_right.trans (hW i)⟩

end Side

section Labels
variable {P F : ℂ → ℂ} {y₀ x₀ : ℂ} {p : ℕ} {D V K W : ZMod p → Set ℂ}
  {φ Θ φ' Θ' : ZMod p → ℂ → ℂ} (S₀ : Side P y₀ D V φ Θ) (S₁ : Side F x₀ K W φ' Θ')
  {U : Set ℂ} (hW : ∀ i, W i ⊆ U)
include S₀ S₁

/-- every end `D_i` goes to an end `K_j` -/
lemma exists_label {h k : ℂ → ℂ} (X : Ident h k (⋃ i, D i) (⋃ i, K i) U) (i : ZMod p) :
    ∃ j, EndTo h (D i) (K j) :=
  by
  obtain ⟨y, hy, -, h1⟩ :=
    exists_end X (S₀.A i) (subset_iUnion D i) (S₀.iso 0 i) (S₁.GG_open 0) (S₁.sub_GG 0)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  obtain ⟨z, hz⟩ := (S₁.C.conn j).nonempty
  have hj : y ∈ W j := hj
  have e :
    connectedComponentIn (Side.GG F W 0) y = connectedComponentIn (Side.GG F W 0) z :=
    by
    rw [S₁.comp_GG 0 (i := j) hj, S₁.comp_GG 0 (i := j) (S₁.N.sub j hz)]
    exact
      ((S₁.N.cell j).conn.isPreconnected.connectedComponentIn hj).trans
        ((S₁.N.cell j).conn.isPreconnected.connectedComponentIn (S₁.N.sub j hz)).symm
  have h2 := S₁.prim_GG 0 hz
  rw [Side.Tn0] at h2
  rw [e, h2] at h1
  exact ⟨j, h1⟩

include hW in
/--
**Homotopic identifications send an end to the same end.** `h'` is only defined off the bigger set
`P^{-n}(D)`, and its homotopy to `h` need not be proper.
-/
theorem same_end {h k h' k' : ℂ → ℂ} {U' : Set ℂ} (X : Ident h k (⋃ i, D i) (⋃ i, K i) U)
    {n : ℕ} (X' : Ident h' k' (Surf.Tn P D n) (Surf.Tn F K n) U') {T : ℝ × ℂ → ℂ}
    (hT : Htpy T h' h (Surf.Tn P D n)ᶜ (U \ ⋃ i, K i)) {i j : ZMod p}
    (he : EndTo h (D i) (K j)) : EndTo h' (D i) (K j) :=
  by
  classical
  obtain ⟨y, hy, ⟨ρ₁, r1, r2⟩, h1⟩ :=
    exists_end X' (S₀.A i) (S₀.sub_Tn n i) (S₀.iso n i) (S₁.GG_open n) (S₁.sub_GG n)
  obtain ⟨ρ₂, s1, s2⟩ :=
    end_deg X (S₀.A i) (S₁.A j) (subset_iUnion D i) (subset_iUnion K j) (S₀.iso 0 i)
      (S₁.iso' hW j) he
  set Q := connectedComponentIn (Side.GG F W n) y
  suffices h : (K j ∩ Q).Nonempty by
    obtain ⟨z, hz, hzQ⟩ := h
    have e : Q = connectedComponentIn (Side.GG F W n) z := connectedComponentIn_eq hzQ
    rw [e, S₁.prim_GG n hz] at h1; exact h1
  by_contra hne
  have hd : Disjoint Q (K j) :=
    (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)).symm
  obtain ⟨w₀, hw₀⟩ : (ring (min ρ₁ ρ₂)).Nonempty :=
    ⟨(((1 + min ρ₁ ρ₂) / 2 : ℝ) : ℂ),
      by
      have := lt_min r1 s1
      constructor <;> rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] <;>
        linarith⟩
  have m1 : ∀ t, circ w₀ t ∈ ring ρ₁ := fun t => by
    rw [ring, mem_ofPred_eq, circ_norm]
    exact ⟨hw₀.1, hw₀.2.trans_le (min_le_left _ _)⟩
  have c1 : Continuous fun t => φ i (circ w₀ t) :=
    (S₀.A i).φc.comp_continuous (circ_cont w₀) fun t => (m1 t).1
  have c2 : Continuous fun t => h' (φ i (circ w₀ t)) :=
    X'.hc.comp_continuous c1 fun t => (r2 _ (m1 t)).1
  have d1 :=
    (S₁.A j).cell_deg (S₁.cell_GG n hy) hd (a := fun t => h' (φ i (circ w₀ t)))
      c2.continuousOn (fun t _ => (r2 _ (m1 t)).2) (by rw [circ_closed])
  have H : FreeHtpy (K j)ᶜ (fun t => h' (φ i (circ w₀ t))) fun t => h (φ i (circ w₀ t)) :=
    by
    refine
      ⟨fun z => T (z.re, φ i (circ w₀ z.im)), ?_, fun z hz h =>
        (hT.maps (mk_mem_prod (show z.re ∈ Icc (0 : ℝ) 1 from hz.1) (r2 _ (m1 z.im)).1)).2
          (mem_iUnion.2 ⟨j, h⟩),
        fun t _ => ?_, fun t _ => ?_, fun s _ => ?_⟩
    · have hT' := hT.cont
      refine
        hT'.comp (Complex.continuous_re.prodMk (c1.comp Complex.continuous_im)).continuousOn
          fun z (hz : z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) => ?_
      exact mk_mem_prod hz.1 (r2 _ (m1 z.im)).1
    · simpa using hT.zero _ (r2 _ (m1 t)).1
    · simpa using hT.one _ (r2 _ (m1 t)).1
    · simp [← circ_closed]
  exact s2 w₀ ⟨hw₀.1, hw₀.2.trans_le (min_le_right _ _)⟩ (((S₁.A j).deg_eq H).symm.trans d1)

omit S₀ S₁ in
/-- an end goes to only one place -/
lemma EndTo.meet {h : ℂ → ℂ} {E K₁ K₂ : Set ℂ} {φ Θ : ℂ → ℂ} (A : Ann E φ Θ)
    (h1 : EndTo h E K₁) (h2 : EndTo h E K₂) {O₁ O₂ : Set ℂ} (o1 : IsOpen O₁)
    (o2 : IsOpen O₂) (k1 : K₁ ⊆ O₁) (k2 : K₂ ⊆ O₂) : (O₁ ∩ O₂).Nonempty :=
  by
  obtain ⟨A₁, a1, a2, a3⟩ := h1 O₁ o1 k1
  obtain ⟨A₂, b1, b2, b3⟩ := h2 O₂ o2 k2
  obtain ⟨ρ, r1, r2⟩ := A.thin (A₁ ∩ A₂) (a1.inter b1) (subset_inter a2 b2)
  have hw : 1 < ‖(((1 + ρ) / 2 : ℝ) : ℂ)‖ ∧ ‖(((1 + ρ) / 2 : ℝ) : ℂ)‖ < ρ := by
    constructor <;> rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] <;> linarith
  have := r2 _ hw.1 hw.2
  exact ⟨_, a3 _ ⟨this.1, A.φn _ hw.1⟩, b3 _ ⟨this.2, A.φn _ hw.1⟩⟩

omit S₀ S₁ in
/-- `EndTo` passes through the maps: if `F ∘ h' = h ∘ P`. -/
lemma EndTo.push {h h' : ℂ → ℂ} {E E' K₁ : Set ℂ} {A : Set ℂ} (hPc : Continuous P)
    (e : ∀ z ∈ Aᶜ, F (h' z) = h (P z)) (hE : ∃ O, IsOpen O ∧ E ⊆ O ∧ O ∩ A ⊆ E)
    (hPE : MapsTo P E E') (hPE' : ∀ z ∈ Aᶜ, P z ∉ E') (h1 : EndTo h E' K₁) :
    EndTo (fun z => F (h' z)) E K₁ := fun O hO hF =>
  by
  obtain ⟨O₀, o1, o2, o3⟩ := hE
  obtain ⟨O', a1, a2, a3⟩ := h1 O hO hF
  refine
    ⟨O₀ ∩ P ⁻¹' O', o1.inter (a1.preimage hPc), subset_inter o2 fun z hz => a2 (hPE hz),
      fun z hz => ?_⟩
  have hzA : z ∈ Aᶜ := fun h => hz.2 (o3 ⟨hz.1.1, h⟩)
  change F (h' z) ∈ O
  rw [e z hzA]; exact a3 _ ⟨hz.1.2, hPE' z hzA⟩

include hW in
/-- the labels are equivariant -/
lemma label_succ {h k h' k' : ℂ → ℂ} {U' : Set ℂ} (X : Ident h k (⋃ i, D i) (⋃ i, K i) U)
    (X' : Ident h' k' (Surf.Tn P D 1) (Surf.Tn F K 1) U') {T : ℝ × ℂ → ℂ}
    (hT : Htpy T h' h (Surf.Tn P D 1)ᶜ (U \ ⋃ i, K i))
    (e : ∀ z ∈ (Surf.Tn P D 1)ᶜ, F (h' z) = h (P z)) {i j j' : ZMod p}
    (he : EndTo h (D i) (K j)) (he' : EndTo h (D (i + 1)) (K j')) : j' = j + 1 :=
  by
  have h1 := same_end S₀ S₁ hW X X' hT he
  have h2 : EndTo (fun z => F (h' z)) (D i) (K (j + 1)) := fun O hO hF =>
    h1 (F ⁻¹' O) (hO.preimage S₁.B.cont) fun z hz => hF (S₁.C.maps hz)
  have h3 : EndTo (fun z => F (h' z)) (D i) (K j') :=
    EndTo.push S₀.B.cont e (S₀.iso 1 i) (fun z hz => S₀.C.maps hz)
      (fun z hz h => hz (mem_iUnion.2 ⟨_, h⟩)) he'
  by_contra hne
  obtain ⟨z, hz⟩ :=
    EndTo.meet (S₀.A i) h2 h3 (S₁.N.cell _).isOpen (S₁.N.cell _).isOpen (S₁.N.sub _)
      (S₁.N.sub _)
  exact Set.disjoint_left.1 (S₁.N.disj _ _ (Ne.symm hne)) hz.1 hz.2

end Labels
end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval Metric

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp Sys Kahn)
open _root_.MLC.Height (basin cyc HomeoOn Outer Htpy)
open _root_.MLC.Annul (FreeHtpy Ext)
open _root_.MLC.ArmLoop (wind)

lemma Disks.iso {ι : Type} [Finite ι] {D : ι → Set ℂ} {g : ι → ℂ ≃ₜ ℂ} (Δ : Disks D g)
    (i : ι) : ∃ O, IsOpen O ∧ D i ⊆ O ∧ O ∩ (⋃ j, D j) ⊆ D i :=
  by
  classical
  refine
    ⟨(⋃ j ∈ {j | j ≠ i}, D j)ᶜ,
      ((toFinite {j | j ≠ i}).isClosed_biUnion fun j _ =>
          (Δ.compact j).isClosed).isOpen_compl,
      fun z hz h => ?_, fun z hz => ?_⟩
  · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h; exact Set.disjoint_left.1 (Δ.disj j i hj) h hz
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz.2
    by_cases h : j = i
    · exact h ▸ hj
    · exact (hz.1 (mem_iUnion₂.2 ⟨j, h, hj⟩)).elim

section Labels
variable (hS : Annul.Schoenflies) (hBJ : BasinJordan) {a : ℂ} {p : ℕ} [NeZero p]
  (Mo : Height.Model a p) {F : ℂ → ℂ} {x₀ : ℂ} {V K W : ZMod p → Set ℂ}
  {φ Θ φ' Θ' : ZMod p → ℂ → ℂ} (S₀ : Side (f a) 0 (DD a p) V φ Θ) (S₁ : Side F x₀ K W φ' Θ')
  {U : Set ℂ} (hW : ∀ i, W i ⊆ U)
include hS hBJ Mo S₀ S₁ hW

/-- The end at the critical disk goes to the end at the critical continuum: `P⁻¹(D_1)` has one
component, and `P⁻¹(D_{i+1})` has two for `i ≠ 0`. -/
lemma label_zero {h k h' k' : ℂ → ℂ} {U' : Set ℂ} (X : Ident h k (⋃ i, DD a p i) (⋃ i, K i) U)
    (X' : Ident h' k' (Surf.Tn (f a) (DD a p) 1) (Surf.Tn F K 1) U') {T : ℝ × ℂ → ℂ}
    (hT : Htpy T h' h (Surf.Tn (f a) (DD a p) 1)ᶜ (U \ ⋃ i, K i)) (e : ∀ z ∈ (Surf.Tn (f a)
        (DD a p) 1)ᶜ, F (h' z) = h (f a z)) (hU' : IsOpen U') (hKU : Surf.Tn F K 1 ⊆ U')
        {i : ZMod p} (hi : i ≠ 0)
    (he : EndTo h (DD a p i) (K 0)) (he' : EndTo h (DD a p (i + 1)) (K 1)) : False := by
  classical
  obtain ⟨g₁, Δ₁⟩ := disks1 hS hBJ Mo
  have hU1 : ⋃ j, D1 a p j = Surf.Tn (f a) (DD a p) 1 := un_D1 hBJ Mo
  let ι : ZMod p ⊕ {i : ZMod p // i ≠ 0} := Sum.inr ⟨i, hi⟩
  have A₁ := ann_of_chart Δ₁ ι
  have hsub : ∀ j, D1 a p j ⊆ Surf.Tn (f a) (DD a p) 1 := fun j => hU1 ▸ subset_iUnion _ j
  have hiso : ∀ j, ∃ O, IsOpen O ∧ D1 a p j ⊆ O ∧ O ∩ Surf.Tn (f a) (DD a p) 1 ⊆ D1 a p j :=
      fun j => hU1 ▸ Δ₁.iso j
  have hP : MapsTo (f a) (D1 a p ι) (DD a p (i + 1)) := by
    rintro _ ⟨z, hz, rfl⟩
    change f a (-z) ∈ _
    rw [Prim.f_neg]; exact S₀.C.maps hz
  -- both ends at `D_i` and at `-D_i` go to `K_0`
  have h1 : EndTo h' (DD a p i) (K 0) := same_end S₀ S₁ hW X X' hT he
  obtain ⟨y, hy, ⟨ρ₁, r1, r2⟩, h2⟩ := exists_end X' A₁ (hsub ι) (hiso ι) (S₁.GG_open 1)
      (S₁.sub_GG 1)
  have h3 : EndTo (fun z => F (h' z)) (D1 a p ι) (K 1) := EndTo.push S₀.B.cont e (hiso ι)
      hP (fun z hz h => hz (mem_iUnion.2 ⟨_, h⟩)) he'
  have h4 : EndTo h' (D1 a p ι) (K 0) := by
    obtain ⟨O, o1, o2, o3⟩ := h3 (W 1) (S₁.N.cell 1).isOpen (S₁.N.sub 1)
    obtain ⟨ρ₂, s1, s2⟩ := A₁.thin O o1 o2
    obtain ⟨w, hw⟩ : (ring (min ρ₁ ρ₂)).Nonempty := ⟨(((1 + min ρ₁ ρ₂) / 2 : ℝ) : ℂ), by
      have := lt_min r1 s1
      constructor <;> rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] <;> linarith⟩
    have m1 := (r2 w ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩).2
    have m2 : F (h' (g₁ ι w)) ∈ W 1 := o3 _ ⟨s2 w hw.1 (hw.2.trans_le (min_le_right _ _)),
        A₁.φn w hw.1⟩
    have hcv : F x₀ ∈ W 1 := by have := S₁.N.sub _ (S₁.C.maps S₁.C.crit); rwa [zero_add] at this
    have hc : IsPreconnected (F ⁻¹' W 1) := S₁.B.pre_conn (S₁.N.cell 1).conn.isPreconnected hcv
    have e1 : connectedComponentIn (Side.GG F W 1) y = F ⁻¹' W 1 := by
      rw [connectedComponentIn_eq m1, S₁.comp_GG 1 (i := 1) m2]; exact hc.connectedComponentIn m2
    have e2 : connectedComponentIn (Side.GG F W 1) x₀ = F ⁻¹' W 1 := by
      rw [S₁.comp_GG 1 (i := 1) hcv]; exact hc.connectedComponentIn hcv
    rw [e1, ← e2, S₁.prim_GG 1 S₁.C.crit] at h2; exact h2
  -- but the punctured neighborhoods of `K_0` are connected
  obtain ⟨O₁, a1, a2, a3⟩ := S₀.iso 1 i
  have hdj : Disjoint (DD a p i) (D1 a p ι) := Δ₁.disj (Sum.inl i) ι (by simp [ι])
  have hcl : IsClosed (Surf.Tn (f a) (DD a p) 1 \ DD a p i) := by
    have : Surf.Tn (f a) (DD a p) 1 \ DD a p i = Surf.Tn (f a) (DD a p) 1 \ O₁ := by
      ext z; exact ⟨fun hz => ⟨hz.1, fun h => hz.2 (a3 ⟨h, hz.1⟩)⟩, fun hz => ⟨hz.1,
          fun h => hz.2 (a2 h)⟩⟩
    rw [this, ← hU1]; exact (isClosed_iUnion_of_finite fun j => (Δ₁.compact j).isClosed).sdiff a1
  obtain ⟨A, B, b1, b2, b3, b4, b5⟩ := SeparatedNhds.of_isCompact_isClosed (S₀.C.compact i)
      hcl disjoint_sdiff_right
  obtain ⟨O, o1, o2, o3⟩ := X'.dn (A ∪ B) (b1.union b2) fun z hz => by
    by_cases h : z ∈ DD a p i
    · exact Or.inl (b3 h)
    · exact Or.inr (b4 ⟨hz, h⟩)
  obtain ⟨O₂, c1, c2, c3⟩ := S₁.iso 1 0
  obtain ⟨ρ, r3, r4⟩ := (S₁.A 0).thin (O₂ ∩ O ∩ U') ((c1.inter o1).inter hU') fun z hz => ⟨⟨c2 hz,
      o2 (S₁.sub_Tn 1 0 hz)⟩, hKU (S₁.sub_Tn 1 0 hz)⟩
  obtain ⟨O₃, d1, d2, d3⟩ := (S₁.A 0).nbhd ρ r3
  have hR : ∀ w ∈ φ' 0 '' ring ρ, w ∈ U' \ Surf.Tn F K 1 ∧ k' w ∈ A ∪ B := by
    rintro _ ⟨w, hw, rfl⟩
    have h5 := r4 w hw.1 hw.2
    have h6 : φ' 0 w ∉ Surf.Tn F K 1 := fun h => (S₁.A 0).φn w hw.1 (c3 ⟨h5.1.1, h⟩)
    exact ⟨⟨h5.2, h6⟩, o3 _ ⟨⟨h5.1.2, h5.2⟩, h6⟩⟩
  have hRc : IsPreconnected (k' '' (φ' 0 '' ring ρ)) := ((ring_conn ρ).image _ ((S₁.A 0).φc.mono
      fun w hw => hw.1)).image _ (X'.kc.mono fun w hw => (hR w hw).1)
  -- a point near each of the two ends
  have pt : ∀ {E : Set ℂ} {φ Θ : ℂ → ℂ}, Ann E φ Θ → (∃ O, IsOpen O ∧ E ⊆ O ∧ O ∩ Surf.Tn (f a)
      (DD a p) 1 ⊆ E) → EndTo h' E (K 0) → ∀ C, IsOpen C → E ⊆ C → (k' '' (φ' 0 '' ring ρ)
      ∩ C).Nonempty := by
    rintro E φ Θ A ⟨O₄, e1, e2, e3⟩ hE C hC hEC
    obtain ⟨O₅, f1, f2, f3⟩ := hE O₃ d1 d2
    obtain ⟨ρ', s1, s2⟩ := A.thin (O₄ ∩ O₅ ∩ C) ((e1.inter f1).inter hC) fun z hz => ⟨⟨e2 hz,
        f2 hz⟩, hEC hz⟩
    have hw : 1 < ‖(((1 + ρ') / 2 : ℝ) : ℂ)‖ ∧ ‖(((1 + ρ') / 2 : ℝ) : ℂ)‖ < ρ' := by
      constructor <;> rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] <;> linarith
    have h5 := s2 _ hw.1 hw.2
    have h6 := A.φn _ hw.1
    have h7 : φ (((1 + ρ') / 2 : ℝ) : ℂ) ∉ Surf.Tn (f a) (DD a p) 1 := fun h => h6 (e3 ⟨h5.1.1, h⟩)
    have h8 : h' (φ (((1 + ρ') / 2 : ℝ) : ℂ)) ∉ K 0 := fun h => (X'.hm h7).2 (S₁.sub_Tn 1 0 h)
    refine ⟨_, ⟨_, ⟨_, ⟨(S₁.A 0).Θn _ h8, d3 _ ⟨f3 _ ⟨h5.1.2, h6⟩, h8⟩⟩, (S₁.A 0).φΘ _ h8⟩,
        X'.kh _ h7⟩, h5.2⟩
  have h9 := hRc.subset_left_of_subset_union b1 b2 b5 (by rintro _ ⟨w, hw, rfl⟩; exact (hR w
      hw).2) (pt (S₀.A i) (S₀.iso 1 i) h1 A b1 b3)
  obtain ⟨z, hz, hzB⟩ := pt A₁ (hiso ι) h4 B b2 fun z hz => b4 ⟨hsub ι hz, fun h =>
      Set.disjoint_left.1 hdj h hz⟩
  exact Set.disjoint_left.1 b5 (h9 hz) hzB

/--
**A marking sends the end at `D_i` to the end at `K_i`.** Not stated in the paper: Theorem 2.5 and
the definition of "marked" only give the homeomorphisms, but the paper uses the marking
to compare the arcs at `K_i` with those at `D_i` for the same `i`. -/
theorem label {h k h' k' : ℂ → ℂ} {U' : Set ℂ} (X : Ident h k (⋃ i, DD a p i) (⋃ i, K i) U)
    (X' : Ident h' k' (Surf.Tn (f a) (DD a p) 1) (Surf.Tn F K 1) U') {T : ℝ × ℂ → ℂ}
    (hT : Htpy T h' h (Surf.Tn (f a) (DD a p) 1)ᶜ (U \ ⋃ i, K i))
    (e : ∀ z ∈ (Surf.Tn (f a) (DD a p) 1)ᶜ, F (h' z) = h (f a z)) (hU' : IsOpen U')
    (hKU : Surf.Tn F K 1 ⊆ U') (i : ZMod p) : EndTo h (DD a p i) (K i) :=
  by
  choose lb hlb using exists_label S₀ S₁ X
  have h1 : ∀ i, lb (i + 1) = lb i + 1 := fun i =>
    label_succ S₀ S₁ hW X X' hT e (hlb i) (hlb (i + 1))
  have h2 : ∀ n : ℕ, lb n = lb 0 + n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [h1, ih, add_assoc]
  have h3 : ∀ i, lb i = lb 0 + i := fun i => by rw [← ZMod.natCast_zmod_val i]; exact h2 _
  have h4 : lb 0 = 0 := by
    by_contra hne
    have h5 : lb (-lb 0) = 0 := by rw [h3]; ring
    have h6 : lb (-lb 0 + 1) = 1 := by rw [h1, h5, zero_add]
    have a1 := hlb (-lb 0)
    have a2 := hlb (-lb 0 + 1)
    rw [h5] at a1; rw [h6] at a2
    exact label_zero hS hBJ Mo S₀ S₁ hW X X' hT e hU' hKU (neg_ne_zero.2 hne) a1 a2
  have := hlb i
  rwa [h3, h4, zero_add] at this

end Labels

/-!
## 10. The homeomorphisms `h_{n,t}` of Lemma 2.6, with the homotopies between consecutive ones
-/

section Rows
open _root_.MLC.PlanarPairs (Double lift_htp lift_homeo homeoOn_injOn)

/--
one stage: `A m = h_{m+t,t}`, `B m = h_{m+t+1,t+1}`, `T m` is a homotopy from `h_{m+1+t,t}` to `B m`
-/
structure Row (P F : ℂ → ℂ) (D 𝒦 : Set ℂ) (V : ℕ → Set ℂ) (N t : ℕ) (A B : ℕ → ℂ → ℂ)
    (T : ℕ → ℝ × ℂ → ℂ) : Prop where
  hA : ∀ m, m + t ≤ N → HomeoOn (A m) (P^[t] ⁻¹' D)ᶜ (V (m + t) \ F^[t] ⁻¹' 𝒦)
  hB :
    ∀ m, m + t + 1 ≤ N → HomeoOn (B m) (P^[t + 1] ⁻¹' D)ᶜ (V (m + t + 1) \ F^[t + 1] ⁻¹' 𝒦)
  eB : ∀ m, m + t + 1 ≤ N → ∀ z ∈ (P^[t + 1] ⁻¹' D)ᶜ, F (B m z) = A m (P z)
  hT :
    ∀ m,
      m + t + 1 ≤ N →
        Htpy (T m) (A (m + 1)) (B m) (P^[t + 1] ⁻¹' D)ᶜ (V (m + t + 1) \ F^[t] ⁻¹' 𝒦)

lemma row_next {P F : ℂ → ℂ} {x₀ : ℂ} (Bd : Double F x₀) (hP : IsProperMap P) {D 𝒦 : Set ℂ}
    (hD : IsClosed D) (hDP : D ⊆ P ⁻¹' D) (hinv : ∀ t, 𝒦 ⊆ F^[t] ⁻¹' 𝒦) (hcv : F x₀ ∈ 𝒦)
    (h2 : ∀ w ∉ D, (P ⁻¹' { w }).ncard = 2) {V : ℕ → Set ℂ}
    (hV : ∀ n, V (n + 1) = F ⁻¹' V n) {N t : ℕ} {A B : ℕ → ℂ → ℂ} {T : ℕ → ℝ × ℂ → ℂ}
    (R : Row P F D 𝒦 V N t A B T) :
    ∃ B' T',
      Row P F D 𝒦 V N (t + 1) B B' T' ∧
        ∀ m,
          m + t + 2 ≤ N →
            ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (P^[t + 2] ⁻¹' D)ᶜ, F (T' m q) = T m (q.1, P q.2) :=
  by
  have hXs : ∀ t, (P^[t + 1] ⁻¹' D)ᶜ ⊆ (P^[t] ⁻¹' D)ᶜ := fun t x hx h =>
    hx (by rw [mem_preimage, Function.iterate_succ_apply']; exact hDP h)
  have hX : ∀ t, IsOpen (P^[t] ⁻¹' D)ᶜ := fun t =>
    (hD.preimage (hP.continuous.iterate t)).isOpen_compl
  have hitD : ∀ t, D ⊆ P^[t] ⁻¹' D := fun t => by
    induction t with
    | zero => exact fun z hz => hz
    | succ t ih =>
      exact fun z hz => by rw [mem_preimage, Function.iterate_succ_apply]; exact ih (hDP hz)
  have hPm : ∀ x ∈ (P^[t + 2] ⁻¹' D)ᶜ, P x ∈ (P^[t + 1] ⁻¹' D)ᶜ := fun x hx => hx
  have step :
    ∀ m,
      ∃ L : ℝ × ℂ → ℂ,
        m + t + 2 ≤ N →
          ContinuousOn L (Icc 0 1 ×ˢ (P^[t + 2] ⁻¹' D)ᶜ) ∧
            (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (P^[t + 2] ⁻¹' D)ᶜ, F (L q) = T m (q.1, P q.2)) ∧
              ∀ x ∈ (P^[t + 2] ⁻¹' D)ᶜ, L (0, x) = B (m + 1) x :=
    fun m => by
    by_cases hm : m + t + 2 ≤ N
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hm⟩
    have hT := R.hT m (by omega)
    obtain ⟨L, l⟩ :=
      lift_htp Bd (X := (P^[t + 2] ⁻¹' D)ᶜ) (Γ := fun q => T m (q.1, P q.2)) (L₀ :=
        B (m + 1))
        (hT.cont.comp
          (continuous_fst.prodMk (hP.continuous.comp continuous_snd)).continuousOn
          fun q hq => ⟨hq.1, hPm _ hq.2⟩)
        (fun q hq h => (hT.maps (mk_mem_prod hq.1 (hPm _ hq.2))).2 (h ▸ hinv t hcv))
        ((R.hB (m + 1) (by omega)).1.mono (hXs _))
        (fun x hx => by
          rw [R.eB (m + 1) (by omega) x (hXs _ hx)]
          exact (hT.zero _ (hPm x hx)).symm)
    exact ⟨L, fun _ => l⟩
  choose L hL using step
  refine
    ⟨fun m x => L m (1, x), L,
      ⟨fun m hm => ?_, fun m hm => ?_, fun m hm z hz => ?_, fun m hm => ?_⟩, fun m hm =>
      (hL m hm).2.1⟩
  · have := R.hB m (by omega); exact this
  · have hT := R.hT m (by omega)
    obtain ⟨l1, l2, l3⟩ := hL m (by omega)
    have :=
      lift_homeo Bd hP (hX (t + 1)) (fun w hw => h2 w fun h => hw (hitD _ h))
        (R.hB m (by omega)) (Γ := T m) (L := L m)
        (fun s hs w hw h => (hT.maps (mk_mem_prod hs hw)).2 (h ▸ hinv t hcv)) hT.one
        (fun h => h.2 (hinv _ hcv)) l1 l2
        (fun x hx y hy e =>
          homeoOn_injOn (R.hB (m + 1) (by omega)) (hXs _ hx) (hXs _ hy)
            (by simpa only [l3 x hx, l3 y hy] using e))
    have e :
      V (m + (t + 1) + 1) \ F^[t + 1 + 1] ⁻¹' 𝒦 = F ⁻¹' (V (m + t + 1) \ F^[t + 1] ⁻¹' 𝒦) :=
      by rw [hV, preimage_sdiff]; rfl
    rw [e]; exact this
  · obtain ⟨l1, l2, l3⟩ := hL m (by omega)
    rw [l2 (1, z) (mk_mem_prod i1 hz)]; exact (R.hT m (by omega)).one _ (hPm z hz)
  · obtain ⟨l1, l2, l3⟩ := hL m (by omega)
    refine ⟨l1, fun q hq => ?_, l3, fun _ _ => rfl⟩
    have h3 := (R.hT m (by omega)).maps (mk_mem_prod hq.1 (hPm _ hq.2))
    rw [← l2 q hq] at h3
    have e : V (m + (t + 1) + 1) \ F^[t + 1] ⁻¹' 𝒦 = F ⁻¹' (V (m + t + 1) \ F^[t] ⁻¹' 𝒦) :=
      by rw [hV, preimage_sdiff]; rfl
    rw [e]; exact h3

/--
**[Jas26a, Lemma 2.6], in the form in which it is used.** The statement of the lemma gives
`h_{n,t} ≃ h_{n,0}` in `Uₙ \ 𝒦`; the proof of Lemma 4.1 needs `h_{n,t} ≃ h_{n,t+1}` in the smaller
surface
`Uₙ \ F^{-t}(𝒦)`, by homotopies `T n t` that are lifts of each other. This is what the paper's
proof constructs.
-/
theorem rows {P F : ℂ → ℂ} {x₀ : ℂ} (Bd : Double F x₀) (hP : IsProperMap P) {D 𝒦 : Set ℂ}
    (hD : IsClosed D) (hDP : D ⊆ P ⁻¹' D) (hinv : ∀ t, 𝒦 ⊆ F^[t] ⁻¹' 𝒦) (hcv : F x₀ ∈ 𝒦)
    (h2 : ∀ w ∉ D, (P ⁻¹' { w }).ncard = 2) {V : ℕ → Set ℂ}
    (hV : ∀ n, V (n + 1) = F ⁻¹' V n) {N : ℕ} {q₀ q₁ : ℕ → ℂ → ℂ} {T₀ : ℕ → ℝ × ℂ → ℂ}
    (R₀ : Row P F D 𝒦 V N 0 q₀ q₁ T₀) :
    ∃ (hh : ℕ → ℕ → ℂ → ℂ) (T : ℕ → ℕ → ℝ × ℂ → ℂ),
      (∀ n, hh n 0 = q₀ n) ∧
        (∀ n ≤ N, ∀ t ≤ n, HomeoOn (hh n t) (P^[t] ⁻¹' D)ᶜ (V n \ F^[t] ⁻¹' 𝒦)) ∧
          (∀ n < N,
              ∀ t ≤ n, ∀ z ∈ (P^[t + 1] ⁻¹' D)ᶜ, F (hh (n + 1) (t + 1) z) = hh n t (P z)) ∧
            (∀ n ≤ N,
                ∀ t < n,
                  Htpy (T n t) (hh n t) (hh n (t + 1)) (P^[t + 1] ⁻¹' D)ᶜ
                    (V n \ F^[t] ⁻¹' 𝒦)) ∧
              ∀ n < N,
                ∀ t < n,
                  ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (P^[t + 2] ⁻¹' D)ᶜ,
                    F (T (n + 1) (t + 1) q) = T n t (q.1, P q.2) :=
  by
  classical
  let St := (ℕ → ℂ → ℂ) × (ℕ → ℂ → ℂ) × (ℕ → ℝ × ℂ → ℂ)
  have nx :
    ∀ t (s : St),
      ∃ s' : (ℕ → ℂ → ℂ) × (ℕ → ℝ × ℂ → ℂ),
        Row P F D 𝒦 V N t s.1 s.2.1 s.2.2 →
          Row P F D 𝒦 V N (t + 1) s.2.1 s'.1 s'.2 ∧
            ∀ m,
              m + t + 2 ≤ N →
                ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (P^[t + 2] ⁻¹' D)ᶜ,
                  F (s'.2 m q) = s.2.2 m (q.1, P q.2) :=
    fun t s => by
    by_cases h : Row P F D 𝒦 V N t s.1 s.2.1 s.2.2
    · obtain ⟨B', T', h'⟩ := row_next Bd hP hD hDP hinv hcv h2 hV h
      exact ⟨(B', T'), fun _ => h'⟩
    · exact ⟨default, fun h' => absurd h' h⟩
  choose g hg using nx
  let st : ℕ → St := fun t => Nat.rec (q₀, q₁, T₀) (fun t s => (s.2.1, g t s)) t
  have hst : ∀ t, Row P F D 𝒦 V N t (st t).1 (st t).2.1 (st t).2.2 := fun t => by
    induction t with
    | zero => exact R₀
    | succ t ih => exact (hg t (st t) ih).1
  have e1 : ∀ t, (st (t + 1)).1 = (st t).2.1 := fun t => rfl
  refine
    ⟨fun n t => (st t).1 (n - t), fun n t => (st t).2.2 (n - t - 1), fun n => rfl,
      fun n hn t ht => ?_, fun n hn t ht z hz => ?_, fun n hn t ht => ?_,
      fun n hn t ht q hq => ?_⟩
  · have := (hst t).hA (n - t) (by omega)
    rwa [Nat.sub_add_cancel ht] at this
  · have := (hst t).eB (n - t) (by omega) z hz
    dsimp only; rw [show n + 1 - (t + 1) = n - t by omega, e1]; exact this
  · have := (hst t).hT (n - t - 1) (by omega)
    dsimp only
    rw [e1, show n - (t + 1) = n - t - 1 by omega]
    rwa [show n - t - 1 + t + 1 = n by omega, show n - t - 1 + 1 = n - t by omega] at this
  · dsimp only
    rw [show n + 1 - (t + 1) - 1 = n - t - 1 by omega]
    exact (hg t (st t) (hst t)).2 (n - t - 1) (by omega) q hq

end Rows
end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval Metric

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp Sys Kahn)
open _root_.MLC.Height (basin cyc HomeoOn Outer Htpy)
open _root_.MLC.Annul (FreeHtpy Ext)
open _root_.MLC.ArmLoop (wind)
open Complex (exp)

/-! ## 11. Filling the disks that are not primary -/

/-- `c` and `d` are homotopic in `Y` relative to their ends -/
def RelHtp (Y : Set ℂ) (c d : ℝ → ℂ) : Prop :=
  ∃ G : ℝ × ℝ → ℂ,
    ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧
      MapsTo G (Icc 0 1 ×ˢ Icc 0 1) Y ∧
        (∀ s ∈ Icc (0 : ℝ) 1, G (0, s) = c s) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, G (1, s) = d s) ∧
            (∀ r ∈ Icc (0 : ℝ) 1, G (r, 0) = c 0) ∧ ∀ r ∈ Icc (0 : ℝ) 1, G (r, 1) = c 1

/--
**PROVED** (`PlaneArcs.malnormal`; textbook: in the free group `π₁` of a planar surface with at
least three ends the subgroup generated by a peripheral loop is maximal cyclic, and maximal cyclic
subgroups of free groups
are malnormal; Lyndon-Schupp, Combinatorial Group Theory, Chapter I.2; Farb-Margalit, Primer on
mapping class groups, Section 1.1). `U` is an open disk and the `K i` are at least two disjoint
full continua in it.
If `H` is a free homotopy in `U \ 𝒦` between two loops in an annulus around `K i`, not
contractible in it, then the path of the base point is homotopic relative to its ends into the
annulus.
The paper uses this at the end of the paragraph after Lemma 2.6 ("each of these is determined by
its stabilizer, which is generated by a peripheral loop, since `χ(ℂ \ D) = 1 - p < 0`").
-/
def Malnormal : Prop :=
  ∀ (U : Set ℂ) (ι : Type) [Finite ι] [Nontrivial ι] (K : ι → Set ℂ) (φ Θ : ι → ℂ → ℂ),
    Surf.Cell U →
      (∀ i, IsCompact (K i)) →
        (∀ i, IsConnected (K i)) →
          (∀ i, K i ⊆ U) →
            (∀ i j, i ≠ j → Disjoint (K i) (K j)) →
              (∀ i, Ann (K i) (φ i) (Θ i)) →
                ∀ (i : ι) (ρ : ℝ),
                  1 < ρ →
                    φ i '' ring ρ ⊆ U \ ⋃ j, K j →
                      ∀ (a b : ℝ → ℂ) (H : ℂ → ℂ),
                        (∀ t ∈ Icc (0 : ℝ) 1, a t ∈ φ i '' ring ρ) →
                          (∀ t ∈ Icc (0 : ℝ) 1, b t ∈ φ i '' ring ρ) →
                            wind (fun t => Θ i (a t)) 0 ≠ 0 →
                              ContinuousOn H (Icc 0 1 ×ℂ Icc 0 1) →
                                MapsTo H (Icc 0 1 ×ℂ Icc 0 1) (U \ ⋃ j, K j) →
                                  (∀ t ∈ Icc (0 : ℝ) 1, H (t * Complex.I) = a t) →
                                    (∀ t ∈ Icc (0 : ℝ) 1, H (1 + t * Complex.I) = b t) →
                                      (∀ s ∈ Icc (0 : ℝ) 1, H s = H (s + Complex.I)) →
                                        ∃ c : ℝ → ℂ,
                                          ContinuousOn c (Icc 0 1) ∧
                                            (∀ s ∈ Icc (0 : ℝ) 1, c s ∈ φ i '' ring ρ) ∧
                                              c 0 = a 0 ∧
                                                c 1 = b 0 ∧
                                                  RelHtp (U \ ⋃ j, K j) c fun s => H s

lemma ring_convex (ρ : ℝ) : Convex ℝ (exp ⁻¹' ring ρ) :=
  by
  have : exp ⁻¹' ring ρ = Complex.reLm ⁻¹' {x : ℝ | 1 < Real.exp x ∧ Real.exp x < ρ} := by
    ext z; simp only [ring, mem_preimage, mem_ofPred_eq, Complex.norm_exp]; rfl
  rw [this]
  have ho : OrdConnected {x : ℝ | 1 < Real.exp x ∧ Real.exp x < ρ} :=
    ⟨fun x hx y hy z hz =>
      ⟨lt_of_lt_of_le hx.1 (Real.exp_le_exp.2 hz.1),
        lt_of_le_of_lt (Real.exp_le_exp.2 hz.2) hy.2⟩⟩
  exact ho.convex.linear_preimage _

/-- the segment from `z` to `w` -/
def seg2 (s : ℝ) (z w : ℂ) : ℂ := ((1 - s : ℝ) : ℂ) * z + ((s : ℝ) : ℂ) * w
@[simp] lemma seg2_zero (z w : ℂ) : seg2 0 z w = z := by simp [seg2]
@[simp] lemma seg2_one (z w : ℂ) : seg2 1 z w = w := by simp [seg2]
@[simp] lemma seg2_self (s : ℝ) (z : ℂ) : seg2 s z z = z := by simp only [seg2]; push_cast; ring
lemma seg2_mem {C : Set ℂ} (hC : Convex ℝ C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z w : ℂ}
    (hz : z ∈ C) (hw : w ∈ C) : seg2 s z w ∈ C :=
  by
  have := hC hz hw (sub_nonneg.2 hs.2) hs.1 (by ring)
  unfold seg2; simpa only [Complex.real_smul] using this
lemma seg2_cont {X : Type*} [TopologicalSpace X] {A : Set X} {s : X → ℝ} {z w : X → ℂ}
    (hs : ContinuousOn s A) (hz : ContinuousOn z A) (hw : ContinuousOn w A) :
    ContinuousOn (fun x => seg2 (s x) (z x) (w x)) A :=
  ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hs)).mul hz).add
    ((Complex.continuous_ofReal.comp_continuousOn hs).mul hw)

/-- logarithms along an open path -/
lemma log_lift {u : ℝ → ℂ} (hu : ContinuousOn u (Ioo 0 1))
    (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, u t ≠ 0) {ζ : ℂ} (hζ : exp ζ = u (1 / 2)) :
    ∃ L : ℝ → ℂ,
      ContinuousOn L (Ioo 0 1) ∧ L (1 / 2) = ζ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, exp (L t) = u t :=
  by
  have m :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (1 - s) * (1 / 2) + s * t ∈ Ioo (0 : ℝ) 1 :=
    fun s hs t ht =>
    by
    have := (convex_Ioo (0 : ℝ) 1) ih ht (sub_nonneg.2 hs.2) hs.1 (by ring)
    simpa only [smul_eq_mul] using this
  obtain ⟨L, l1, l2, l3⟩ :=
    lift_cov (G := exp) (F := {0}) Complex.isCoveringMapOn_exp (H := fun q =>
      u ((1 - q.1) * (1 / 2) + q.1 * q.2))
      (hu.comp (by fun_prop) fun q hq => m _ hq.1 _ hq.2)
      (fun s hs t ht => h0 _ (m s hs t ht)) (γ := fun _ => ζ) continuousOn_const fun t _ =>
      by simp [hζ]
  refine
    ⟨fun t => L (1, t), l1.comp (by fun_prop) fun t ht => ⟨i1, ht⟩, ?_, fun t ht => by
      simpa using l2 (1, t) ⟨i1, ht⟩⟩
      -- the lift of the constant path at `1/2` is constant
  have h1 : EqOn (fun s => L (s, 1 / 2)) (fun _ => ζ) (Icc 0 1) :=
    by
    have hc : ContinuousOn (fun s => L (s, 1 / 2)) (Icc 0 1) :=
      l1.comp (by fun_prop) fun s hs => ⟨hs, ih⟩
    refine
      Surf.lift_unique Complex.isCoveringMapOn_exp isPreconnected_Icc hc continuousOn_const
        (fun s hs => ?_) (fun s _ => Complex.exp_ne_zero _) i0 (l3 _ ih)
    have h3 : exp (L (s, 1 / 2)) = _ := l2 (s, 1 / 2) ⟨hs, ih⟩
    refine h3.trans ?_
    dsimp only; rw [hζ]; congr 1; ring
  exact h1 i1

/--
**The collar piece.** Two paths `u₀, u₁` that converge to the end `K` inside an annulus, joined by
a path `d` that is homotopic into the annulus, are the sides of a strip that converges to `K`.
-/
lemma half {K : Set ℂ} {φ Θ : ℂ → ℂ} (A : Ann K φ Θ) {ρ : ℝ} {Y : Set ℂ}
    (hY : φ '' ring ρ ⊆ Y) {u₀ u₁ c d : ℝ → ℂ} (h₀ : ContinuousOn u₀ (Ioo 0 1))
    (h₁ : ContinuousOn u₁ (Ioo 0 1)) (m₀ : ∀ t ∈ Ioo (0 : ℝ) 1, u₀ t ∈ φ '' ring ρ)
    (m₁ : ∀ t ∈ Ioo (0 : ℝ) 1, u₁ t ∈ φ '' ring ρ)
    (e₀ : ∀ O, IsOpen O → K ⊆ O → ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → u₀ t ∈ O)
    (e₁ : ∀ O, IsOpen O → K ⊆ O → ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → u₁ t ∈ O)
    (hc : ContinuousOn c (Icc 0 1)) (mc : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ φ '' ring ρ)
    (c0 : c 0 = u₀ (1 / 2)) (c1 : c 1 = u₁ (1 / 2)) (hcd : RelHtp Y c d) :
    ∃ E : ℝ × ℝ → ℂ,
      ContinuousOn E (Icc 0 1 ×ˢ Ioc 0 1) ∧
        MapsTo E (Icc 0 1 ×ˢ Ioc 0 1) Y ∧
          (∀ O,
              IsOpen O →
                K ⊆ O →
                  ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, t < δ → E (s, t) ∈ O) ∧
            (∀ t ∈ Ioc (0 : ℝ) 1, E (0, t) = u₀ (min t (1 / 2))) ∧
              (∀ t ∈ Ioc (0 : ℝ) 1, E (1, t) = u₁ (min t (1 / 2))) ∧
                ∀ s ∈ Icc (0 : ℝ) 1, E (s, 1) = d s :=
  by
  have hn : ∀ {z}, z ∈ φ '' ring ρ → z ∉ K := fun {z} h => by
    obtain ⟨w, hw, rfl⟩ := h
    exact A.φn w hw.1
  have hr : ∀ {z}, z ∈ φ '' ring ρ → Θ z ∈ ring ρ := fun {z} h => by
    obtain ⟨w, hw, rfl⟩ := h; rw [A.Θφ w hw.1]; exact hw
  obtain ⟨M, k1, k2⟩ :=
    _root_.MLC.ArmLoop.exists_log_path (J := fun t => Θ (c t)) (q := 0)
      (A.Θc.comp hc fun t ht => hn (mc t ht)) fun t ht => A.ne0 (hn (mc t ht))
  simp only [sub_zero] at k2
  obtain ⟨L₀, a1, a2, a3⟩ :=
    log_lift (A.Θc.comp h₀ fun t ht => hn (m₀ t ht)) (fun t ht => A.ne0 (hn (m₀ t ht)))
      (ζ := M 0) (by rw [k2 0 i0, c0]; rfl)
  obtain ⟨L₁, b1, b2, b3⟩ :=
    log_lift (A.Θc.comp h₁ fun t ht => hn (m₁ t ht)) (fun t ht => A.ne0 (hn (m₁ t ht)))
      (ζ := M 1) (by rw [k2 1 i1, c1]; rfl)
  have a3 : ∀ t ∈ Ioo (0 : ℝ) 1, exp (L₀ t) = Θ (u₀ t) := a3
  have b3 : ∀ t ∈ Ioo (0 : ℝ) 1, exp (L₁ t) = Θ (u₁ t) := b3
  obtain ⟨G, g1, g2, g3, g4, g5, g6⟩ := hcd
  set R := exp ⁻¹' ring ρ with hRd
  have hR := ring_convex ρ
  have r0 : ∀ t ∈ Ioo (0 : ℝ) 1, L₀ t ∈ R := fun t ht => by
    rw [hRd, mem_preimage]
    rw [a3 t ht]; exact hr (m₀ t ht)
  have r1 : ∀ t ∈ Ioo (0 : ℝ) 1, L₁ t ∈ R := fun t ht => by
    rw [hRd, mem_preimage]
    rw [b3 t ht]; exact hr (m₁ t ht)
  have rM : ∀ t ∈ Icc (0 : ℝ) 1, M t ∈ R := fun t ht => by
    rw [hRd, mem_preimage]
    rw [k2 t ht]; exact hr (mc t ht)
  have φe : ContinuousOn (fun z => φ (exp z)) R :=
    A.φc.comp Complex.continuous_exp.continuousOn fun z hz => hz.1
  have φY : ∀ z ∈ R, φ (exp z) ∈ Y := fun z hz => hY (mem_image_of_mem _ hz)
  have n1 : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → t ≤ 1 / 2 → t ∈ Ioo (0 : ℝ) 1 := fun ht h =>
    ⟨ht.1, by linarith⟩
  have n2 : ∀ {t : ℝ}, 1 / 2 ≤ t → t ≤ 3 / 4 → 4 * t - 2 ∈ Icc (0 : ℝ) 1 := fun h h' =>
    ⟨by linarith, by linarith⟩
  have n3 : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → 3 / 4 ≤ t → 4 * t - 3 ∈ Icc (0 : ℝ) 1 :=
    fun ht h =>
    ⟨by linarith, by linarith [ht.2]⟩
      -- the three pieces
  let E₁ : ℝ × ℝ → ℂ := fun q => φ (exp (seg2 q.1 (L₀ q.2) (L₁ q.2)))
  let E₂ : ℝ × ℝ → ℂ := fun q => φ (exp (seg2 (4 * q.2 - 2) (seg2 q.1 (M 0) (M 1)) (M q.1)))
  let E₃ : ℝ × ℝ → ℂ := fun q => G (4 * q.2 - 3, q.1)
  let E : ℝ × ℝ → ℂ := fun q =>
    if q.2 ≤ 1 / 2 then E₁ q else if q.2 ≤ 3 / 4 then E₂ q else E₃ q
  have q1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, seg2 s (L₀ t) (L₁ t) ∈ R :=
    fun s hs t ht => seg2_mem hR hs (r0 t ht) (r1 t ht)
  have q2 :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, seg2 r (seg2 s (M 0) (M 1)) (M s) ∈ R :=
    fun s hs r hr => seg2_mem hR hr (seg2_mem hR hs (rM 0 i0) (rM 1 i1)) (rM s hs)
  have φM : ∀ s ∈ Icc (0 : ℝ) 1, φ (exp (M s)) = c s := fun s hs => by
    rw [k2 s hs, A.φΘ _ (hn (mc s hs))]
  have φ0 : ∀ t ∈ Ioo (0 : ℝ) 1, φ (exp (L₀ t)) = u₀ t := fun t ht => by
    rw [a3 t ht, A.φΘ _ (hn (m₀ t ht))]
  have φ1 : ∀ t ∈ Ioo (0 : ℝ) 1, φ (exp (L₁ t)) = u₁ t := fun t ht => by
    rw [b3 t ht, A.φΘ _ (hn (m₁ t ht))]
  refine ⟨E, ?_, ?_, fun O hO hF => ?_, fun t ht => ?_, fun t ht => ?_, fun s hs => ?_⟩
  · refine
      glue_on (k := fun q : ℝ × ℝ => q.2) continuous_snd ?_
        (glue_on (k := fun q : ℝ × ℝ => q.2) continuous_snd ?_ ?_ ?_) ?_
    · exact
        φe.comp
          (seg2_cont (by fun_prop) (a1.comp (by fun_prop) fun q hq => n1 hq.1.2 hq.2)
            (b1.comp (by fun_prop) fun q hq => n1 hq.1.2 hq.2))
          fun q hq => q1 _ hq.1.1 _ (n1 hq.1.2 hq.2)
    · exact
        φe.comp
          (seg2_cont (by fun_prop) (seg2_cont (by fun_prop) (by fun_prop) (by fun_prop))
            (k1.comp (by fun_prop) fun q hq => hq.1.1.1))
          fun q hq => q2 _ hq.1.1.1 _ (n2 hq.1.2 hq.2)
    · exact g1.comp (by fun_prop) fun q hq => ⟨n3 hq.1.1.2 hq.2, hq.1.1.1⟩
    · rintro ⟨s, t⟩ hq (rfl : t = 3 / 4)
      have hs : s ∈ Icc (0 : ℝ) 1 := hq.1.1
      simp only [E₂, E₃]; norm_num
      rw [φM s hs, g3 s hs]
    · rintro ⟨s, t⟩ hq (rfl : t = 1 / 2)
      have hs : s ∈ Icc (0 : ℝ) 1 := hq.1
      have : (1 / 2 : ℝ) ≤ 3 / 4 := by norm_num
      simp only [E₁, E₂, ite_eq_left this, a2, b2]; norm_num
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    simp only [E]
    split_ifs with h h'
    · exact φY _ (q1 s hs t (n1 ht h))
    · exact φY _ (q2 s hs _ (n2 (not_le.1 h).le h'))
    · exact g2 ⟨n3 ht (not_le.1 h').le, hs⟩
  · obtain ⟨ρ', s1, s2⟩ := A.thin O hO hF
    obtain ⟨O', o1, o2, o3⟩ := A.nbhd ρ' s1
    obtain ⟨δ, d1, d2⟩ := e₀ O' o1 o2
    obtain ⟨δ', d3, d4⟩ := e₁ O' o1 o2
    refine ⟨min (min δ δ') (1 / 2), by positivity, fun s hs t ht hd => ?_⟩
    have h1 : t < δ := hd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : t < δ' := hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : t ≤ 1 / 2 := (hd.trans_le (min_le_right _ _)).le
    have ht' := n1 ht h3
    have p0 : L₀ t ∈ exp ⁻¹' ring ρ' := by rw [mem_preimage]; rw [a3 t ht']; exact ⟨A.Θn _ (hn (m₀
        t ht')), o3 _ ⟨d2 t ht' h1, hn (m₀ t ht')⟩⟩
    have p1 : L₁ t ∈ exp ⁻¹' ring ρ' := by
      rw [mem_preimage]; rw [b3 t ht']
      exact ⟨A.Θn _ (hn (m₁ t ht')), o3 _ ⟨d4 t ht' h2, hn (m₁ t ht')⟩⟩
    have h4 := seg2_mem (ring_convex ρ') hs p0 p1
    simp only [E, ite_eq_left h3]
    exact s2 _ h4.1 h4.2
  · simp only [E]
    split_ifs with h h'
    · simp only [E₁, seg2_zero, min_eq_left h]; exact φ0 t (n1 ht h)
    · simp only [E₂, seg2_zero, seg2_self, min_eq_right (not_le.1 h).le]; rw [φM 0 i0, c0]
    · simp only [E₃, min_eq_right (not_le.1 h).le]; rw [g5 _ (n3 ht (not_le.1 h').le), c0]
  · simp only [E]
    split_ifs with h h'
    · simp only [E₁, seg2_one, min_eq_left h]; exact φ1 t (n1 ht h)
    · simp only [E₂, seg2_one, seg2_self, min_eq_right (not_le.1 h).le]; rw [φM 1 i1, c1]
    · simp only [E₃, min_eq_right (not_le.1 h).le]; rw [g6 _ (n3 ht (not_le.1 h').le), c1]
  · have h1 : ¬(1 : ℝ) ≤ 1 / 2 := by norm_num
    have h2 : ¬(1 : ℝ) ≤ 3 / 4 := by norm_num
    simp only [E, ite_eq_right h1, ite_eq_right h2, E₃]
    rw [show (4 * 1 - 3 : ℝ) = 1 by norm_num]; exact g4 s hs

section Fill
variable {P F : ℂ → ℂ} {y₀ x₀ : ℂ} {p : ℕ} {D V K W : ZMod p → Set ℂ}
  {φ Θ φ' Θ' : ZMod p → ℂ → ℂ} (S₀ : Side P y₀ D V φ Θ) (S₁ : Side F x₀ K W φ' Θ')
  {U : Set ℂ} (hW : ∀ i, W i ⊆ U)
include S₀ S₁ hW

/-- One end of the filling argument. `β` is a path that starts at `D_i` and avoids `P^{-n}(D)`. -/
lemma side (hM : Malnormal) [NeZero p] (hp : 2 ≤ p) (hU : Surf.Cell U) {h k h' : ℂ → ℂ}
    (X : Ident h k (⋃ i, D i) (⋃ i, K i) U) {n : ℕ} (hc' : ContinuousOn h' (Surf.Tn P D n)ᶜ)
    {T : ℝ × ℂ → ℂ}
    (hT : Htpy T h' h (Surf.Tn P D n)ᶜ (U \ ⋃ i, K i)) {i : ZMod p} (he : EndTo h (D i) (K i))
        (he' : EndTo h' (D i) (K i)) {β : ℝ → ℂ} (hβ : ContinuousOn β (Ioo 0 1))
    (hβD : ∀ t ∈ Ioo (0 : ℝ) 1, β t ∉ Surf.Tn P D n) (hβi : ∀ O, IsOpen O → D i ⊆ O → ∃ δ > 0,
        ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → β t ∈ O) :
    ∃ c₀ > 0, ∀ c ∈ Ioo 0 c₀, ∃ E : ℝ × ℝ → ℂ, ContinuousOn E (Icc 0 1 ×ˢ Ioc 0 1)
        ∧ MapsTo E (Icc 0 1 ×ˢ Ioc 0 1) (U \ ⋃ i, K i) ∧
      (∀ O, IsOpen O → K i ⊆ O → ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, t < δ → E (s,
          t) ∈ O) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, E (0, t) = h' (β (2 * c * min t (1 / 2)))) ∧ (∀ t ∈ Ioc (0 : ℝ) 1,
          E (1, t) = h (β (2 * c * min t (1 / 2)))) ∧ ∀ s ∈ Icc (0 : ℝ) 1, E (s, 1) = T (s, β c)
          := by
  obtain ⟨O₁, p1, p2, p3, p4⟩ := S₁.iso' hW i
  obtain ⟨ρ, q1, q2⟩ := (S₁.A i).thin O₁ p1 p2
  have hsub : φ' i '' ring ρ ⊆ U \ ⋃ j, K j := by
    rintro _ ⟨w, hw, rfl⟩
    have := q2 w hw.1 hw.2
    exact ⟨p4 this, fun h => (S₁.A i).φn w hw.1 (p3 ⟨this, h⟩)⟩
  obtain ⟨O₂, s1, s2, s3⟩ := (S₁.A i).nbhd ρ q1
  obtain ⟨A₁, a1, a2, a3⟩ := he O₂ s1 s2
  obtain ⟨A₂, b1, b2, b3⟩ := he' O₂ s1 s2
  obtain ⟨O₃, c1, c2, c3⟩ := S₀.iso n i
  obtain ⟨r₁, d1, d2⟩ := (S₀.A i).thin (A₁ ∩ A₂ ∩ O₃) ((a1.inter b1).inter c1) fun z hz => ⟨⟨a2
      hz, b2 hz⟩, c2 hz⟩
  obtain ⟨r₂, f1, f2⟩ := end_deg X (S₀.A i) (S₁.A i) (subset_iUnion D i) (subset_iUnion K i)
      (S₀.iso 0 i) (S₁.iso' hW i) he
  obtain ⟨O₄, g1, g2, g3⟩ := (S₀.A i).nbhd (min r₁ r₂) (lt_min d1 f1)
  obtain ⟨δ, δ0, hδ⟩ := hβi O₄ g1 g2
  -- points of the ring around `D_i` go to the ring around `K_i`
  have out : ∀ w ∈ ring r₁, φ i w ∉ Surf.Tn P D n := fun w hw h => (S₀.A i).φn w hw.1 (c3 ⟨(d2 w
      hw.1 hw.2).2, h⟩)
  have hD0 : ∀ z ∉ Surf.Tn P D n, z ∉ ⋃ j, D j := fun z hz h => hz (by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h; exact S₀.sub_Tn n j hj)
  have hh : ∀ w ∈ ring r₁, h (φ i w) ∈ φ' i '' ring ρ := fun w hw => by
    have h1 : h (φ i w) ∉ K i := fun h1 => (X.hm (hD0 _ (out w hw))).2 (mem_iUnion.2 ⟨i, h1⟩)
    exact ⟨_, ⟨(S₁.A i).Θn _ h1, s3 _ ⟨a3 _ ⟨(d2 w hw.1 hw.2).1.1, (S₀.A i).φn w hw.1⟩, h1⟩⟩,
        (S₁.A i).φΘ _ h1⟩
  have hh' : ∀ w ∈ ring r₁, h' (φ i w) ∈ φ' i '' ring ρ := fun w hw => by
    have h1 : h' (φ i w) ∉ K i := fun h1 => by
      have := hT.maps (mk_mem_prod i0 (out w hw)); rw [hT.zero _ (out w hw)] at this
      exact this.2 (mem_iUnion.2 ⟨i, h1⟩)
    exact ⟨_, ⟨(S₁.A i).Θn _ h1, s3 _ ⟨b3 _ ⟨(d2 w hw.1 hw.2).1.2, (S₀.A i).φn w hw.1⟩, h1⟩⟩,
        (S₁.A i).φΘ _ h1⟩
  have hβn : ∀ t ∈ Ioo (0 : ℝ) 1, β t ∉ D i := fun t ht h => hβD t ht (S₀.sub_Tn n i h)
  have hβr : ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → Θ i (β t) ∈ ring (min r₁ r₂) := fun t ht hd => ⟨(S₀.A
      i).Θn _ (hβn t ht), g3 _ ⟨hδ t ht hd, hβn t ht⟩⟩
  have r1 : ∀ {w}, w ∈ ring (min r₁ r₂) → w ∈ ring r₁ := fun h => ⟨h.1, h.2.trans_le (min_le_left
      _ _)⟩
  have r2 : ∀ {w}, w ∈ ring (min r₁ r₂) → w ∈ ring r₂ := fun h => ⟨h.1, h.2.trans_le (min_le_right
      _ _)⟩
  refine ⟨min (δ / 2) (1 / 2), by positivity, fun c hc => ?_⟩
  have hc1 : 2 * c < δ := by linarith [hc.2.trans_le (min_le_left _ _)]
  have hc2 : 2 * c < 1 := by linarith [hc.2.trans_le (min_le_right (δ / 2) (1 / 2))]
  have hc0 : 0 < c := hc.1
  have hct : ∀ t ∈ Ioo (0 : ℝ) 1, 2 * c * t ∈ Ioo (0 : ℝ) 1 ∧ 2 * c * t < δ := fun t ht => by
    have h1 : 2 * c * t < 2 * c := by nlinarith [ht.2]
    exact ⟨⟨by have := ht.1; positivity, h1.trans hc2⟩, h1.trans hc1⟩
  have hcI : c ∈ Ioo (0 : ℝ) 1 := ⟨hc0, by linarith⟩
  set w₀ := Θ i (β c) with hw₀
  have w1 : w₀ ∈ ring (min r₁ r₂) := hβr c hcI (by linarith)
  have w2 : φ i w₀ = β c := (S₀.A i).φΘ _ (hβn c hcI)
  have mc : ∀ t, circ w₀ t ∈ ring (min r₁ r₂) :=
    fun t => by rw [ring, mem_ofPred_eq, circ_norm]; exact w1
  have cc : Continuous fun t => φ i (circ w₀ t) := (S₀.A i).φc.comp_continuous (circ_cont w₀)
      fun t => (mc t).1
  have hTc := hT.cont
  -- the free homotopy between the images of the circle
  let H : ℂ → ℂ := fun z => T (z.re, φ i (circ w₀ z.im))
  have H1 : ContinuousOn H (Icc 0 1 ×ℂ Icc 0 1) := by
    refine hTc.comp (Complex.continuous_re.prodMk (cc.comp Complex.continuous_im)).continuousOn
        fun z (hz : z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) => ?_
    exact mk_mem_prod hz.1 (out _ (r1 (mc _)))
  have H2 : MapsTo H (Icc 0 1 ×ℂ Icc 0 1) (U \ ⋃ j, K j) := fun z hz => hT.maps (mk_mem_prod (show
      z.re ∈ Icc (0 : ℝ) 1 from hz.1) (out _ (r1 (mc _))))
  have H3 : ∀ t ∈ Icc (0 : ℝ) 1, H (t * Complex.I) = h' (φ i (circ w₀ t)) :=
      fun t _ => by simpa [H] using hT.zero _ (out _ (r1 (mc t)))
  have H4 : ∀ t ∈ Icc (0 : ℝ) 1, H (1 + t * Complex.I) = h (φ i (circ w₀ t)) := fun t _ => by
      simpa [H] using hT.one _ (out _ (r1 (mc t)))
  have H5 : ∀ s ∈ Icc (0 : ℝ) 1, H s = H (s + Complex.I) := fun s _ => by simp [H, ← circ_closed]
  have hdeg : wind (fun t => Θ' i (h' (φ i (circ w₀ t)))) 0 ≠ 0 := by
    have : FreeHtpy (K i)ᶜ (fun t => h' (φ i (circ w₀ t))) fun t => h (φ i (circ w₀ t)) := ⟨H, H1,
        fun z hz h => (H2 hz).2 (mem_iUnion.2 ⟨i, h⟩), H3, H4, fun s hs => (H5 s hs).symm⟩
    rw [(S₁.A i).deg_eq this]; exact f2 w₀ (r2 w1)
  have : Fact (1 < p) := ⟨hp⟩
  obtain ⟨d, x1, x2, x3, x4, x5⟩ := hM U (ZMod p) K φ' Θ' hU S₁.C.compact S₁.C.conn (fun j =>
      (S₁.N.sub j).trans (hW j)) S₁.C.disj S₁.A i ρ q1 hsub _ _ H (fun t _ => hh' _ (r1 (mc t)))
      (fun t _ => hh _ (r1 (mc t)))
    hdeg H1 H2 H3 H4 H5
  have near : ∀ {q : ℂ → ℂ}, EndTo q (D i) (K i) → ∀ O, IsOpen O → K i ⊆ O → ∃ δ' > 0,
      ∀ t ∈ Ioo (0 : ℝ) 1, t < δ' → q (β (2 * c * t)) ∈ O := fun {q} hq O hO hF => by
    obtain ⟨O', o1, o2, o3⟩ := hq O hO hF
    obtain ⟨δ', e1, e2⟩ := hβi O' o1 o2
    exact ⟨δ', e1, fun t ht hd => o3 _ ⟨e2 _ (hct t ht).1 (by nlinarith [ht.1]), hβn _ (hct t
        ht).1⟩⟩
  have hβc : ContinuousOn (fun t => β (2 * c * t)) (Ioo 0 1) := hβ.comp (by fun_prop)
      fun t ht => (hct t ht).1
  have eβ : ∀ t ∈ Ioo (0 : ℝ) 1, φ i (Θ i (β (2 * c * t))) = β (2 * c * t) := fun t ht => (S₀.A
      i).φΘ _ (hβn _ (hct t ht).1)
  have hhalf : 2 * c * (1 / 2) = c := by ring
  obtain ⟨E, y1, y2, y3, y4, y5, y6⟩ := half (S₁.A i) hsub (u₀ := fun t => h' (β (2 * c * t)))
      (u₁ := fun t => h (β (2 * c * t))) (hc'.comp hβc fun t ht => hβD _ (hct t ht).1)
    (X.hc.comp hβc fun t ht => hD0 _ (hβD _ (hct t ht).1))
            (fun t ht => by rw [← eβ t ht]; exact hh' _ (r1
            (hβr _ (hct t ht).1 (hct t ht).2)))
            (fun t ht => by rw [← eβ t ht]; exact hh _ (r1 (hβr _ (hct t ht).1 (hct t ht).2)))
    (near he') (near he) x1 x2 (by rw [x3, circ_zero, w2, hhalf]) (by rw [x4, circ_zero, w2,
        hhalf]) x5
  refine ⟨E, y1, y2, y3, y4, y5, fun s hs => ?_⟩
  rw [y6 s hs]; simp [H, circ_zero, w2]

end Fill

/-- The time change of the filling argument: it stops at the times `c` and `1 - c`. -/
def slow (c t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then 2 * c * min (3 * t) (1 / 2)
  else
    if t ≤ 2 / 3 then c + (3 * t - 1) * (1 - 2 * c)
    else 1 - 2 * c * min (3 * (1 - t)) (1 / 2)

lemma slow_cont (c : ℝ) : Continuous (slow c) :=
  by
  unfold slow
  refine
    Continuous.if_le (by fun_prop)
      (Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_)
      (by fun_prop) (by fun_prop) ?_
  · rintro t rfl; norm_num; ring
  · rintro t rfl; norm_num; ring

lemma slow_half (c : ℝ) : slow c (1 / 2) = 1 / 2 := by
  have h1 : ¬ (1 / 2 : ℝ) ≤ 1 / 3 := by norm_num
  have h2 : (1 / 2 : ℝ) ≤ 2 / 3 := by norm_num
  rw [slow, ite_eq_right h1, ite_eq_left h2]; ring

lemma slow_bd {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    slow c t ∈ Ioo (0 : ℝ) 1 ∧ slow c t ≤ 3 * t ∧ 1 - slow c t ≤ 3 * (1 - t) :=
  by
  obtain ⟨c1, c2⟩ := hc
  obtain ⟨t1, t2⟩ := ht
  unfold slow
  split_ifs with h h'
  · have m1 : 0 < min (3 * t) (1 / 2) := by positivity
    have m2 := min_le_left (3 * t) (1 / 2)
    have m3 := min_le_right (3 * t) (1 / 2)
    have : 2 * c * min (3 * t) (1 / 2) ≤ min (3 * t) (1 / 2) :=
      mul_le_of_le_one_left m1.le (by linarith)
    exact ⟨⟨by positivity, by linarith⟩, by linarith, by nlinarith [mul_pos c1 m1]⟩
  · rw [not_le] at h
    have h1 : 0 ≤ (3 * t - 1) * (1 - 2 * c) := mul_nonneg (by linarith) (by linarith)
    have h2 : (3 * t - 1) * (1 - 2 * c) ≤ 1 - 2 * c :=
      mul_le_of_le_one_left (by linarith) (by linarith)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by nlinarith⟩
  · rw [not_le] at h h'
    have m1 : 0 < min (3 * (1 - t)) (1 / 2) := lt_min (by linarith) (by norm_num)
    have m2 := min_le_left (3 * (1 - t)) (1 / 2)
    have m3 := min_le_right (3 * (1 - t)) (1 / 2)
    have : 2 * c * min (3 * (1 - t)) (1 / 2) ≤ min (3 * (1 - t)) (1 / 2) :=
      mul_le_of_le_one_left m1.le (by linarith)
    have := mul_pos c1 m1
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- a time change does not change the class -/
lemma slow_hom {V F : Set ℂ} {γ : ℝ → ℂ} (hγ : OPath F γ)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ V) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ H,
      OHtp F H ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ V) ∧
          (∀ t ∈ Ioo (0 : ℝ) 1, H (0, t) = γ t) ∧
            (∀ t ∈ Ioo (0 : ℝ) 1, H (1, t) = γ (slow c t)) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1 / 2) = γ (1 / 2) :=
  by
  have m :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Ioo (0 : ℝ) 1,
        (1 - s) * t + s * slow c t ∈ Ioo (0 : ℝ) 1 ∧
          (1 - s) * t + s * slow c t ≤ 3 * t ∧
            1 - ((1 - s) * t + s * slow c t) ≤ 3 * (1 - t) :=
    fun s hs t ht => by
    obtain ⟨h1, h2, h3⟩ := slow_bd hc ht
    have := (convex_Ioo (0 : ℝ) 1) ht h1 (sub_nonneg.2 hs.2) hs.1 (by ring)
    exact
      ⟨by simpa only [smul_eq_mul] using this, by nlinarith [hs.1, hs.2, ht.1], by
        nlinarith [hs.1, hs.2, ht.2]⟩
  refine
    ⟨fun q => γ ((1 - q.1) * q.2 + q.1 * slow c q.2),
      ⟨hγ.cont.comp
          (((continuous_const.sub continuous_fst).mul continuous_snd).add
              (continuous_fst.mul ((slow_cont c).comp continuous_snd))).continuousOn
          fun q hq => (m _ hq.1 _ hq.2).1,
        fun s hs t ht => hγ.avoid _ (m s hs t ht).1, fun O hO hF => ?_, fun O hO hF => ?_⟩,
      fun s hs t ht => hV _ (m s hs t ht).1, fun t _ => by simp, fun t _ => by simp,
      fun s _ => ?_⟩
  · obtain ⟨δ, h1, h2⟩ := hγ.src O hO hF
    exact
      ⟨δ / 3, by positivity, fun s hs t ht hd =>
        h2 _ (m s hs t ht).1 (by linarith [(m s hs t ht).2.1])⟩
  · obtain ⟨δ, h1, h2⟩ := hγ.tgt O hO hF
    exact
      ⟨δ / 3, by positivity, fun s hs t ht hd =>
        h2 _ (m s hs t ht).1 (by linarith [(m s hs t ht).2.2])⟩
  · simp only [slow_half]; congr 1; ring

section Fill
variable {P F : ℂ → ℂ} {y₀ x₀ : ℂ} {p : ℕ} {D V K W : ZMod p → Set ℂ}
  {φ Θ φ' Θ' : ZMod p → ℂ → ℂ} (S₀ : Side P y₀ D V φ Θ) (S₁ : Side F x₀ K W φ' Θ')
  {U : Set ℂ} (hW : ∀ i, W i ⊆ U)
include S₀ S₁ hW

/--
**The filling argument** (the paragraph after Lemma 2.6). `h'` identifies `ℂ \ P^{-n}(D)` with `U
\ F^{-n}(𝒦)`, and is homotopic in `U \ 𝒦` to `h`, by a homotopy `T` that need not be proper. Then
`h'` and `h` carry a path `β` of `ℂ \ P^{-n}(D)` that joins two of the `D_i` to paths that are
homotopic as proper paths of `U \ 𝒦`. Here the path is pushed off the disks that are filled,
instead of
changing `h'` near them. The point at time `1/2` moves as in `T`. -/
theorem fill (hM : Malnormal) [NeZero p] (hp : 2 ≤ p) (hU : Surf.Cell U) {h k h' : ℂ → ℂ}
    (X : Ident h k (⋃ i, D i) (⋃ i, K i) U) {n : ℕ} (hc' : ContinuousOn h' (Surf.Tn P D n)ᶜ)
    {T : ℝ × ℂ → ℂ} (hT : Htpy T h' h (Surf.Tn P D n)ᶜ (U \ ⋃ i, K i))
    (he : ∀ i, EndTo h (D i) (K i)) (he' : ∀ i, EndTo h' (D i) (K i)) {β : ℝ → ℂ}
    (hβ : ContinuousOn β (Ioo 0 1)) (hβD : ∀ t ∈ Ioo (0 : ℝ) 1, β t ∉ Surf.Tn P D n)
    {i j : ZMod p}
    (hi : ∀ O, IsOpen O → D i ⊆ O → ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → β t ∈ O)
    (hj : ∀ O, IsOpen O → D j ⊆ O → ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < δ → β t ∈ O) :
    ∃ c ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ H,
        OHtp (⋃ i, K i) H ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ U) ∧
            (∀ t ∈ Ioo (0 : ℝ) 1, H (0, t) = h' (β (slow c t))) ∧
              (∀ t ∈ Ioo (0 : ℝ) 1, H (1, t) = h (β (slow c t))) ∧
                ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1 / 2) = T (s, β (1 / 2)) :=
  by
  obtain ⟨c₀, a1, a2⟩ := side S₀ S₁ hW hM hp hU X hc' hT (he i) (he' i) hβ hβD hi
  obtain ⟨c₁, b1, b2⟩ :=
    side S₀ S₁ hW hM hp hU X hc' hT (he j) (he' j) (β := flip β)
      (hβ.comp (by fun_prop) fun t ht => io ht) (fun t ht => hβD _ (io ht)) fun O hO hF =>
      by
        obtain ⟨δ, h1, h2⟩ := hj O hO hF
        exact ⟨δ, h1, fun t ht hd => h2 _ (io ht) (by linarith)⟩
  set c := min (min c₀ c₁) (1 / 2) / 2 with hc
  have h0 : 0 < min (min c₀ c₁) (1 / 2) := by positivity
  have c1 : c < c₀ := by
    linarith [(min_le_left (min c₀ c₁) (1 / 2)).trans (min_le_left _ _)]
  have c2 : c < c₁ := by
    linarith [(min_le_left (min c₀ c₁) (1 / 2)).trans (min_le_right _ _)]
  have c3 : c ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨by positivity, by linarith [min_le_right (min c₀ c₁) (1 / 2)]⟩
  obtain ⟨E, e1, e2, e3, e4, e5, e6⟩ := a2 c ⟨c3.1, c1⟩
  obtain ⟨E', f1, f2, f3, f4, f5, f6⟩ := b2 c ⟨c3.1, c2⟩
  have m1 : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t ≤ 1 / 3 → 3 * t ∈ Ioc (0 : ℝ) 1 := fun ht h =>
    ⟨by linarith [ht.1], by linarith⟩
  have m3 : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → 2 / 3 ≤ t → 3 * (1 - t) ∈ Ioc (0 : ℝ) 1 :=
    fun ht h => ⟨by linarith [ht.2], by linarith⟩
  have m2 :
    ∀ {t : ℝ}, 1 / 3 ≤ t → t ≤ 2 / 3 → c + (3 * t - 1) * (1 - 2 * c) ∈ Ioo (0 : ℝ) 1 :=
    fun {t} h h' =>
    by
    have h1 : 0 ≤ (3 * t - 1) * (1 - 2 * c) := mul_nonneg (by linarith) (by linarith [c3.2])
    have h2 : (3 * t - 1) * (1 - 2 * c) ≤ 1 - 2 * c :=
      mul_le_of_le_one_left (by linarith [c3.2]) (by linarith)
    exact ⟨by linarith [c3.1], by linarith [c3.1]⟩
  let H : ℝ × ℝ → ℂ := fun q =>
    if q.2 ≤ 1 / 3 then E (q.1, 3 * q.2)
    else
      if q.2 ≤ 2 / 3 then T (q.1, β (c + (3 * q.2 - 1) * (1 - 2 * c)))
      else E' (q.1, 3 * (1 - q.2))
  have maps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ U \ ⋃ i, K i :=
    fun s hs t ht => by
    simp only [H]
    split_ifs with h h'
    · exact e2 ⟨hs, m1 ht h⟩
    · exact hT.maps (mk_mem_prod hs (hβD _ (m2 (not_le.1 h).le h')))
    · exact f2 ⟨hs, m3 ht (not_le.1 h').le⟩
  refine
    ⟨c, c3, H,
      ⟨?_, fun s hs t ht => (maps s hs t ht).2, fun O hO hF => ?_, fun O hO hF => ?_⟩,
      fun s hs t ht => (maps s hs t ht).1, fun t ht => ?_, fun t ht => ?_, fun s hs => ?_⟩
  · refine
      glue_on (k := fun q : ℝ × ℝ => q.2) continuous_snd ?_
        (glue_on (k := fun q : ℝ × ℝ => q.2) continuous_snd ?_ ?_ ?_) ?_
    · exact e1.comp (by fun_prop) fun q hq => ⟨hq.1.1, m1 hq.1.2 hq.2⟩
    · have hTc := hT.cont
      refine
        hTc.comp
          (continuousOn_fst.prodMk (hβ.comp (by fun_prop) fun q hq => m2 hq.1.2 hq.2))
          fun q hq => ?_
      exact mk_mem_prod hq.1.1.1 (hβD _ (m2 hq.1.2 hq.2))
    · exact f1.comp (by fun_prop) fun q hq => ⟨hq.1.1.1, m3 hq.1.1.2 hq.2⟩
    · rintro ⟨s, t⟩ hq (rfl : t = 2 / 3)
      have hs : s ∈ Icc (0 : ℝ) 1 := hq.1.1
      have h1 := f6 s hs
      dsimp only
      rw [show (3 * (1 - 2 / 3) : ℝ) = 1 by norm_num, h1, flip]; congr 3; ring
    · rintro ⟨s, t⟩ hq (rfl : t = 1 / 3)
      have hs : s ∈ Icc (0 : ℝ) 1 := hq.1
      have h1 := e6 s hs
      have h2 : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
      simp only [ite_eq_left h2]
      rw [show (3 * (1 / 3) : ℝ) = 1 by norm_num, h1]; congr 3; ring
  · obtain ⟨δ, h1, h2⟩ := e3 O hO ((subset_iUnion K i).trans hF)
    refine ⟨min (δ / 3) (1 / 3), by positivity, fun s hs t ht hd => ?_⟩
    have h3 : t ≤ 1 / 3 := (hd.trans_le (min_le_right _ _)).le
    simp only [H, ite_eq_left h3]
    exact h2 s hs _ (m1 ht h3) (by linarith [hd.trans_le (min_le_left _ _)])
  · obtain ⟨δ, h1, h2⟩ := f3 O hO ((subset_iUnion K j).trans hF)
    refine ⟨min (δ / 3) (1 / 3), by positivity, fun s hs t ht hd => ?_⟩
    have h3 : 2 / 3 < t := by linarith [hd.trans_le (min_le_right _ _)]
    have h4 : ¬t ≤ 1 / 3 := by linarith
    simp only [H, ite_eq_right h4, ite_eq_right (not_le.2 h3)]
    exact h2 s hs _ (m3 ht h3.le) (by linarith [hd.trans_le (min_le_left _ _)])
  · simp only [H, slow]
    split_ifs with h h'
    · exact e4 _ (m1 ht h)
    · exact hT.zero _ (hβD _ (m2 (not_le.1 h).le h'))
    · exact f4 _ (m3 ht (not_le.1 h').le)
  · simp only [H, slow]
    split_ifs with h h'
    · exact e5 _ (m1 ht h)
    · exact hT.one _ (hβD _ (m2 (not_le.1 h).le h'))
    · exact f5 _ (m3 ht (not_le.1 h').le)
  · have h1 : ¬(1 / 2 : ℝ) ≤ 1 / 3 := by norm_num
    have h2 : (1 / 2 : ℝ) ≤ 2 / 3 := by norm_num
    simp only [H, ite_eq_right h1, ite_eq_left h2]; congr 3; ring

end Fill
end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval Metric

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp Sys Kahn)
open _root_.MLC.Height (basin cyc HomeoOn Outer Htpy)
open _root_.MLC.Annul (FreeHtpy Ext)

/-! ## 12. The marking of a planar pair -/

lemma cell_of_unif {ψ : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : Unif ψ U a) : Surf.Cell U :=
  by
  let u := OpenPartialHomeomorph.univBall (E := ℂ) (P := ℂ) 0 1
  have hs : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : u.target = ball 0 1 := OpenPartialHomeomorph.univBall_target _ one_pos
  have hu : IsOpenEmbedding u := u.isOpenEmbedding hs
  have hr : range u = ball 0 1 := by rw [← image_univ, ← hs, u.image_source_eq_target, ht]
  have hb : ∀ z, u z ∈ ball (0 : ℂ) 1 := fun z => hr ▸ mem_range_self z
  have hop : ∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (ψ '' s) :=
    by
    have hA : AnalyticOnNhd ℂ ψ (ball 0 1) := h.diff.analyticOnNhd isOpen_ball
    rcases hA.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | h'
    · have h1 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      have := h.inj h1 h2 ((hw 0 h1).trans (hw _ h2).symm)
      norm_num at this
    · exact h'
  refine
    ⟨fun z => ψ (u z),
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        (h.diff.continuousOn.comp_continuous hu.continuous hb)
        (fun x y e => hu.injective (h.inj (hb x) (hb y) e)) fun s hs => ?_,
      ?_⟩
  · have : (fun z => ψ (u z)) '' s = ψ '' (u '' s) := by rw [image_image]
    rw [this]; exact hop _ (by rintro _ ⟨z, -, rfl⟩; exact hb z) (hu.isOpenMap s hs)
  · rw [show (fun z => ψ (u z)) = ψ ∘ u from rfl, range_comp, hr, h.image]

lemma oneEnd_of_cell {U : Set ℂ} (h : Surf.Cell U) : OneEnd U :=
  by
  obtain ⟨β, h1, rfl⟩ := h
  intro C hC hc
  have h2 : IsCompact (β ⁻¹' C) := h1.isInducing.isCompact_preimage' hc hC
  obtain ⟨R, hR⟩ := h2.isBounded.exists_norm_le
  set r := max R 1
  refine
    ⟨β '' closedBall 0 r, image_subset_range _ _,
      (isCompact_closedBall _ _).image h1.continuous, fun x hx => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hC hx
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 ((hR z hx).trans (le_max_left _ _)))
  · have e : range β \ β '' closedBall 0 r = β '' {w : ℂ | Real.exp (Real.log r) < ‖w‖} :=
      by
      rw [Real.exp_log (by positivity), ← image_univ, ← image_sdiff h1.injective]
      congr 1; ext w; simp
    rw [e]; exact (Annul.ext_conn _).image _ h1.continuous.continuousOn

lemma Ident.congr {h h₁ k : ℂ → ℂ} {D 𝒦 U : Set ℂ} (X : Ident h k D 𝒦 U)
    (e : ∀ z ∉ D, h z = h₁ z) : Ident h₁ k D 𝒦 U :=
  ⟨X.hc.congr fun z hz => (e z hz).symm, fun z hz => e z hz ▸ X.hm hz, X.kc, X.km,
    fun z hz => by rw [← e z hz]; exact X.kh z hz,
    (fun w hw => by
      rw [← e _ (X.km hw)]
      exact X.hk w hw),
    (fun O hO hF => by
      obtain ⟨O', o1, o2, o3⟩ := X.up O hO hF
      exact ⟨O', o1, o2, fun z hz => e z hz.2 ▸ o3 z hz⟩), X.dn⟩

/--
**The marking of a planar pair by the model, up to time `N`**: the homeomorphisms `h`, `h_{n,t}`
with inverses `k`, `k_{n,t}`, and everything the paper uses about them. `L i = K_i`.
-/
structure Mk (a : ℂ) (p : ℕ) (F : ℂ → ℂ) (U : Set ℂ) (L : ZMod p → Set ℂ) (N : ℕ)
    (h k : ℂ → ℂ) (hh kk : ℕ → ℕ → ℂ → ℂ) (T : ℕ → ℕ → ℝ × ℂ → ℂ) : Prop where
  /-- Theorem 2.5, first conclusion, for the pair itself -/
  base : Ident h k (⋃ i, DD a p i) (⋃ i, L i) U
  /-- the end at `D_i` goes to the end at `K_i` -/
  lab : ∀ i, EndTo h (DD a p i) (L i)
  /-- `h_{n,t}` identifies `ℂ \ P^{-t}(D)` with `Uₙ \ F^{-t}(𝒦)` -/
  idn : ∀ n ≤ N, ∀ t ≤ n, Ident (hh n t) (kk n t) (DT a p t) (Surf.Tn F L t) (F^[n] ⁻¹' U)
  labn : ∀ n ≤ N, ∀ t ≤ n, ∀ i, EndTo (hh n t) (DD a p i) (L i)
  /-- `F ∘ h_{n+1,t+1} = h_{n,t} ∘ P` -/
  step : ∀ n < N, ∀ t ≤ n, ∀ z ∉ DT a p (t + 1), F (hh (n + 1) (t + 1) z) = hh n t (f a z)
  /-- `h_{n,t} ≃ h_{n,t+1}` in `Uₙ \ F^{-t}(𝒦)` -/
  hT :
    ∀ n ≤ N,
      ∀ t < n,
        Htpy (T n t) (hh n t) (hh n (t + 1)) (DT a p (t + 1))ᶜ (F^[n] ⁻¹' U \ Surf.Tn F L t)
  eT :
    ∀ n < N,
      ∀ t < n,
        ∀ s ∈ Icc (0 : ℝ) 1,
          ∀ z ∉ DT a p (t + 2), F (T (n + 1) (t + 1) (s, z)) = T n t (s, f a z)
  /--
  the marking `h_{n,0}` of `Uₙ \ 𝒦` and the marking `h` of `U \ 𝒦` agree on arcs of `Uₙ \ 𝒦`
  (Theorem 2.5, second conclusion)
  -/
  near :
    ∀ n ≤ N,
      ∀ γ,
        OPath (⋃ i, L i) γ →
          (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ F^[n] ⁻¹' U) →
            OHom (⋃ i, DD a p i) (fun t => kk n 0 (γ t)) fun t => k (γ t)

/-- the neighborhoods and coordinates used with a marking -/
structure Sides (a : ℂ) (p : ℕ) (F : ℂ → ℂ) (x₀ : ℂ) (U : Set ℂ) (L : ZMod p → Set ℂ)
    (N : ℕ) (V W : ZMod p → Set ℂ) (φ Θ φ' Θ' : ZMod p → ℂ → ℂ) : Prop where
  s₀ : Side (f a) 0 (DD a p) V φ Θ
  s₁ : Side F x₀ L W φ' Θ'
  WU : ∀ n ≤ N, ∀ i, W i ⊆ F^[n] ⁻¹' U
  cell : ∀ n ≤ N, Surf.Cell (F^[n] ⁻¹' U)

lemma un_KK (K : ℕ → Set ℂ) (p : ℕ) [NeZero p] : (⋃ i, Surf.KK K p i) = cyc p K := by
  ext z; simp only [Surf.KK, mem_iUnion, Height.cyc, mem_Iio]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨_, i.val_lt, hi⟩
  · rintro ⟨j, hj, hz⟩; exact ⟨(j : ZMod p), by rwa [ZMod.val_natCast_of_lt hj]⟩

lemma rev_htpy {H : ℝ × ℂ → ℂ} {u v : ℂ → ℂ} {A B : Set ℂ} (h : Htpy H u v A B) :
    Htpy (fun q => H (1 - q.1, q.2)) v u A B :=
  by
  have m : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc := h.cont
  exact
    ⟨hc.comp (by fun_prop) fun q hq => mk_mem_prod (m _ hq.1) hq.2, fun q hq =>
      h.maps (mk_mem_prod (m _ hq.1) hq.2), fun z hz => by simp [h.one z hz], fun z hz => by
      simp [h.zero z hz]⟩

lemma exists_sides (hS : Annul.Schoenflies) (hBJ : BasinJordan) (hE : Annul.ExtRiemann)
    (hCF : Pseudo.CollapseFact) {a : ℂ} {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p]
    {K : ℕ → Set ℂ} (H : Height.PlanarPair F U x₀) (C : Height.PrimitiveCycle F U x₀ p K)
    {N : ℕ} (Mo : Height.Model a p) :
    ∃ V W φ Θ φ' Θ', Sides a p F x₀ U (Surf.KK K p) N V W φ Θ φ' Θ' :=
  by
  have B : Surf.Dbl F x₀ := ⟨PlanarPairs.double_of_planarPair H⟩
  have hC := Surf.cyc_of_primitive B C
  have hP := cyc_model Mo fun i hi => (hBJ a p (NeZero.pos p) Mo i hi).1
  have hUo : IsOpen U := by obtain ⟨ψ, b, h⟩ := H.disk; exact (cell_of_unif h).isOpen
  have hUn : ∀ n, IsOpen (F^[n] ⁻¹' U) := fun n => hUo.preimage (B.cont.iterate n)
  have hU1 : F ⁻¹' U ⊆ U := subset_closure.trans H.sub
  have hmono : ∀ {n m}, n ≤ m → F^[m] ⁻¹' U ⊆ F^[n] ⁻¹' U := fun {n m} h => by
    induction h with
    | refl => exact Subset.rfl
    | step _ ih =>
      exact fun z hz =>
        ih (by
          rw [mem_preimage]
          rw [mem_preimage, Function.iterate_succ_apply'] at hz
          exact hU1 hz)
  have hKU : ∀ n, cyc p K ⊆ F^[n] ⁻¹' U := fun n z hz =>
    PlanarPairs.cycle_sub C
      (PlanarPairs.cycle_inv_iter C n hz)
        -- the source side
  obtain ⟨g, Δ⟩ := exists_disks hS hBJ Mo
  obtain ⟨V, hV⟩ := Δ.nbds
  have s₀ : Side (f a) 0 (DD a p) V (fun i => g i) fun i => (g i).symm :=
    ⟨double_f a, hP, hV, ann_of_chart Δ⟩
      -- the target side
  obtain ⟨R, hR⟩ :=
    Surf.exists_frame hCF B C 0 (hUn N) fun i hi => fun z hz =>
      hKU N (mem_iUnion₂.2 ⟨i, hi, hz⟩)
  choose φ' Θ' hX using fun i : ZMod p =>
    hE (K i.val) (C.compact _ i.val_lt) (C.conn _ i.val_lt) (C.full _ i.val_lt)
      (C.nondeg _ i.val_lt)
  have s₁ : Side F x₀ (Surf.KK K p) R.W φ' Θ' := ⟨B, hC, R.nbds, fun i => ann_of_ext (hX i)⟩
  have hcell : ∀ n, Surf.Cell (F^[n] ⁻¹' U) := fun n => by
    induction n with
    | zero => obtain ⟨ψ, b, h⟩ := H.disk; exact cell_of_unif h
    | succ n ih =>
      rw [Function.iterate_succ]
      exact B.pull_branched ih (hKU n (PlanarPairs.cycle_value C))
  have hWU : ∀ n ≤ N, ∀ i, R.W i ⊆ F^[n] ⁻¹' U := fun n hn i => (hR i).trans (hmono hn)
  refine ⟨V, R.W, _, _, φ', Θ', s₀, s₁, hWU, fun n _ => hcell n⟩

/-- a map homotopic to the identity rel a neighborhood of `𝒦` does not change arcs -/
lemma near_id {Φ : ℂ → ℂ} {U U' 𝒦 O₁ : Set ℂ} {T : ℝ × ℂ → ℂ}
    (hT : Htpy T id Φ (U' \ 𝒦) (U \ 𝒦)) (o1 : IsOpen O₁) (o2 : 𝒦 ⊆ O₁)
    (o3 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ O₁ ∩ (U' \ 𝒦), T (t, z) = z) {γ : ℝ → ℂ}
    (hγ : OPath 𝒦 γ) (hγU : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U') : OHomV U 𝒦 γ fun t => Φ (γ t) :=
  by
  have hγ' : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U' \ 𝒦 := fun t ht => ⟨hγU t ht, hγ.avoid t ht⟩
  have hTc := hT.cont
  refine
    ⟨fun q => T (q.1, γ q.2),
      ⟨hTc.comp (continuousOn_fst.prodMk (hγ.cont.comp continuousOn_snd fun q hq => hq.2))
          fun q hq => mk_mem_prod hq.1 (hγ' _ hq.2),
        fun s hs t ht => (hT.maps (mk_mem_prod hs (hγ' t ht))).2, fun O hO hF => ?_,
        fun O hO hF => ?_⟩,
      fun s hs t ht => (hT.maps (mk_mem_prod hs (hγ' t ht))).1, fun t ht =>
      hT.zero _ (hγ' t ht), fun t ht => hT.one _ (hγ' t ht)⟩
  · obtain ⟨δ, u1, u2⟩ := hγ.src (O ∩ O₁) (hO.inter o1) (subset_inter hF o2)
    exact
      ⟨δ, u1, fun s hs t ht hd => by
        rw [o3 s hs _ ⟨(u2 t ht hd).2, hγ' t ht⟩]
        exact (u2 t ht hd).1⟩
  · obtain ⟨δ, u1, u2⟩ := hγ.tgt (O ∩ O₁) (hO.inter o1) (subset_inter hF o2)
    exact
      ⟨δ, u1, fun s hs t ht hd => by
        rw [o3 s hs _ ⟨(u2 t ht hd).2, hγ' t ht⟩]
        exact (u2 t ht hd).1⟩

/-- nor the labels of the ends -/
lemma lab_pull {Φ g h h₁ : ℂ → ℂ} {D E 𝒦 L U' O₁ : Set ℂ} (hU' : IsOpen U') (hKU : 𝒦 ⊆ U')
    (hL : L ⊆ 𝒦) (o1 : IsOpen O₁) (o2 : 𝒦 ⊆ O₁) (o3 : ∀ z ∈ O₁ ∩ (U' \ 𝒦), Φ z = z)
    (c5 : ∀ z ∈ U', g (Φ z) = z) (hm : ∀ z ∈ Dᶜ, h z ∉ 𝒦) (c7 : ∀ z ∈ Dᶜ, g (h z) = h₁ z)
    (hiso : ∃ O, IsOpen O ∧ E ⊆ O ∧ O ∩ D ⊆ E) (he : EndTo h E L) : EndTo h₁ E L :=
  fun O hO hF =>
  by
  obtain ⟨O', u1, u2, u3⟩ :=
    he (O ∩ O₁ ∩ U') ((hO.inter o1).inter hU') fun z hz =>
      ⟨⟨hF hz, o2 (hL hz)⟩, hKU (hL hz)⟩
  obtain ⟨O'', v1, v2, v3⟩ := hiso
  refine ⟨O' ∩ O'', u1.inter v1, subset_inter u2 v2, fun z hz => ?_⟩
  have hzD : z ∈ Dᶜ := fun h => hz.2 (v3 ⟨hz.1.2, h⟩)
  have h1 := u3 z ⟨hz.1.1, hz.2⟩
  have h3 : Φ (h z) = h z := o3 _ ⟨h1.1.2, h1.2, hm z hzD⟩
  have h4 : g (h z) = h z := by have := c5 _ h1.2; rwa [h3] at this
  rw [← c7 z hzD, h4]; exact h1.1.1

lemma row_idents {a : ℂ} {F k : ℂ → ℂ} {x₀ : ℂ} (B : Surf.Dbl F x₀) {D 𝒦 U : Set ℂ}
    {Φ : ℕ → ℂ → ℂ} {N : ℕ} {hh : ℕ → ℕ → ℂ → ℂ}
    (r1 : ∀ n ≤ N, ∀ t ≤ n, HomeoOn (hh n t) ((f a)^[t] ⁻¹' D)ᶜ (F^[n] ⁻¹' U \ F^[t] ⁻¹' 𝒦))
    (r2 :
      ∀ n < N,
        ∀ t ≤ n, ∀ z ∈ ((f a)^[t + 1] ⁻¹' D)ᶜ, F (hh (n + 1) (t + 1) z) = hh n t (f a z))
    (i0' : ∀ n ≤ N, Ident (hh n 0) (fun w => k (Φ n w)) D 𝒦 (F^[n] ⁻¹' U)) :
    ∃ kk : ℕ → ℕ → ℂ → ℂ,
      (∀ n t, t = 0 → kk n t = fun w => k (Φ n w)) ∧
        ∀ n t,
          n ≤ N →
            t ≤ n → Ident (hh n t) (kk n t) ((f a)^[t] ⁻¹' D) (F^[t] ⁻¹' 𝒦) (F^[n] ⁻¹' U) :=
  by
  classical
  have it :
    ∀ t n,
      n ≤ N →
        t ≤ n → ∀ z ∈ ((f a)^[t] ⁻¹' D)ᶜ, F^[t] (hh n t z) = hh (n - t) 0 ((f a)^[t] z) :=
    fun t => by
    induction t with
    | zero => exact fun n _ _ z _ => rfl
    | succ t ih =>
      intro n hn ht z hz
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Function.iterate_succ_apply, r2 m (by omega) t (by omega) z hz,
        ih m (by omega) (by omega) (f a z) hz, Function.iterate_succ_apply,
        show m + 1 - (t + 1) = m - t by omega]
  have ex :
    ∀ n t,
      ∃ k' : ℂ → ℂ,
        (t = 0 → k' = fun w => k (Φ n w)) ∧
          (n ≤ N →
            t ≤ n → Ident (hh n t) k' ((f a)^[t] ⁻¹' D) (F^[t] ⁻¹' 𝒦) (F^[n] ⁻¹' U)) :=
    fun n t => by
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact ⟨_, fun _ => rfl, fun hn _ => i0' n hn⟩
    by_cases hnt : n ≤ N ∧ t ≤ n
    swap
    · exact ⟨id, fun h => by omega, fun h1 h2 => absurd ⟨h1, h2⟩ hnt⟩
    have e1 : F^[n] ⁻¹' U = F^[t] ⁻¹' (F^[n - t] ⁻¹' U) := by
      rw [← preimage_comp, ← Function.iterate_add, Nat.sub_add_cancel hnt.2]
    obtain ⟨k', X, -⟩ :=
      (i0' (n - t) (by omega)).lift ((Prim.f_cont a).iterate t) (B.cont.iterate t)
        (isClosedMap_of_dbl (double_f a) t) (isClosedMap_of_dbl B t)
        (by rw [← e1]; exact r1 n hnt.1 t hnt.2) (it t n hnt.1 hnt.2)
    exact ⟨k', fun h => by omega, fun _ _ => by rw [e1]; exact X⟩
  choose kk kk0 hkk using ex
  exact ⟨kk, kk0, hkk⟩

lemma row_tot {P F : ℂ → ℂ} {D 𝒦 : Set ℂ} {V : ℕ → Set ℂ} {N : ℕ} {hh : ℕ → ℕ → ℂ → ℂ}
    {T : ℕ → ℕ → ℝ × ℂ → ℂ} (hDP : D ⊆ P ⁻¹' D) (hK0 : ∀ n, 𝒦 ⊆ F^[n] ⁻¹' 𝒦)
    (r1 : ∀ n ≤ N, ∀ t ≤ n, HomeoOn (hh n t) (P^[t] ⁻¹' D)ᶜ (V n \ F^[t] ⁻¹' 𝒦))
    (r3 :
      ∀ n ≤ N,
        ∀ t < n,
          Htpy (T n t) (hh n t) (hh n (t + 1)) (P^[t + 1] ⁻¹' D)ᶜ (V n \ F^[t] ⁻¹' 𝒦)) :
    ∀ n ≤ N, ∀ t ≤ n, Pseudo.Htp (P^[t] ⁻¹' D)ᶜ (V n \ 𝒦) (hh n t) (hh n 0) := fun n hn t =>
  by
  induction t with
  | zero =>
    exact fun _ => Pseudo.Htp.refl (r1 n hn 0 (by omega)).1 (r1 n hn 0 (by omega)).2.1
  | succ t ih =>
    intro ht
    have hs : (P^[t + 1] ⁻¹' D)ᶜ ⊆ (P^[t] ⁻¹' D)ᶜ := fun x hx h =>
      hx (by rw [mem_preimage, Function.iterate_succ_apply']; exact hDP h)
    exact
      ((PlanarPairs.htp_of_htpy (r3 n hn t (by omega))).mono Subset.rfl
            (sdiff_subset_sdiff_right (hK0 t))).symm.trans
        ((ih (by omega)).mono hs Subset.rfl)

lemma second_all {a : ℂ} {F : ℂ → ℂ} {U : Set ℂ} {p : ℕ} {K : ℕ → Set ℂ} {N : ℕ}
    (M : Height.Marked a F U p K N) :
    ∀ n,
      ∃ Φ : ℂ → ℂ,
        (n = 0 → Φ = id) ∧
          (n ≤ N →
            HomeoOn Φ (F^[n] ⁻¹' U) U ∧
              Φ '' cyc p K = cyc p K ∧
                ∃ T,
                  Htpy T id Φ (F^[n] ⁻¹' U \ cyc p K) (U \ cyc p K) ∧
                    ∃ O,
                      IsOpen O ∧
                        cyc p K ⊆ O ∧
                          ∀ t ∈ Icc (0 : ℝ) 1,
                            ∀ z ∈ O ∩ (F^[n] ⁻¹' U \ cyc p K), T (t, z) = z) :=
  fun n => by
  by_cases hn : 1 ≤ n ∧ n ≤ N
  · exact
      ⟨(M.second n hn.1 hn.2).choose, fun h => by omega, fun _ =>
        (M.second n hn.1 hn.2).choose_spec⟩
  · refine ⟨id, fun _ => rfl, fun h2 => ?_⟩
    obtain rfl : n = 0 := by omega
    exact
      ⟨⟨continuousOn_id, fun _ h => h, id, continuousOn_id, fun _ h => h, fun _ _ => rfl,
          fun _ _ => rfl⟩,
        image_id _, fun q => q.2,
        ⟨continuousOn_snd, fun q hq => hq.2, fun _ _ => rfl, fun _ _ => rfl⟩, univ,
        isOpen_univ, subset_univ _, fun _ _ _ _ => rfl⟩

lemma row_zero {P F : ℂ → ℂ} {D 𝒦 : Set ℂ} {V : ℕ → Set ℂ} {N : ℕ} {hh₀ : ℕ → ℕ → ℂ → ℂ}
    (r1 : ∀ n ≤ N, ∀ t ≤ n, HomeoOn (hh₀ n t) (P^[t] ⁻¹' D)ᶜ (V n \ F^[t] ⁻¹' 𝒦))
    (r2 : ∀ m, m + 1 ≤ N → ∀ z ∈ (P^[1] ⁻¹' D)ᶜ, F (hh₀ (m + 1) 1 z) = hh₀ m 0 (P z))
    (r3 :
      ∀ m,
        m + 1 ≤ N →
          ∃ T, Htpy T (hh₀ (m + 1) 1) (hh₀ (m + 1) 0) (P^[1] ⁻¹' D)ᶜ (V (m + 1) \ 𝒦)) :
    ∃ T, Row P F D 𝒦 V N 0 (fun n => hh₀ n 0) (fun n => hh₀ (n + 1) 1) T :=
  by
  have q' :
    ∀ m,
      ∃ T : ℝ × ℂ → ℂ,
        m + 1 ≤ N → Htpy T (hh₀ (m + 1) 0) (hh₀ (m + 1) 1) (P^[1] ⁻¹' D)ᶜ (V (m + 1) \ 𝒦) :=
    fun m => by
    by_cases hm : m + 1 ≤ N
    · obtain ⟨T, hT⟩ := r3 m hm; exact ⟨_, fun _ => rev_htpy hT⟩
    · exact ⟨fun _ => 0, fun h => absurd h hm⟩
  choose T hT using q'
  exact
    ⟨T, fun m hm => r1 m hm 0 (Nat.zero_le _), fun m hm => r1 (m + 1) hm 1 (by omega), r2,
      hT⟩

lemma two_pre {a : ℂ} {p : ℕ} [NeZero p] (hP : Surf.Cyc (f a) 0 (DD a p)) {w : ℂ}
    (hw : w ∉ cyc p (basin a p)) : (f a ⁻¹' { w }).ncard = 2 :=
  by
  have h3 : f a 0 ∈ ⋃ i, DD a p i := mem_iUnion.2 ⟨_, hP.maps hP.crit⟩
  have h4 : f a 0 = a := by simp [f]
  rw [un_DD, h4] at h3
  exact PlanarPairs.f_two a fun h => hw (h ▸ h3)

/-- Lemma 2.6 in the strong form, from the two conclusions of Theorem 2.5 -/
lemma exists_rows {a : ℂ} {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p]
    {K : ℕ → Set ℂ} (H : Height.PlanarPair F U x₀) (C : Height.PrimitiveCycle F U x₀ p K)
    {N : ℕ} (Mo : Height.Model a p) (hP : Surf.Cyc (f a) 0 (DD a p)) (B : Surf.Dbl F x₀)
    {h h' : ℂ → ℂ} {T₁ : ℝ × ℂ → ℂ} {Φ : ℕ → ℂ → ℂ}
    (a1 : HomeoOn h (cyc p (basin a p))ᶜ (U \ cyc p K))
    (b1 : HomeoOn h' (f a ⁻¹' cyc p (basin a p))ᶜ (F ⁻¹' U \ F ⁻¹' cyc p K))
    (e : ∀ z ∈ (f a ⁻¹' cyc p (basin a p))ᶜ, F (h' z) = h (f a z))
    (hT₁ : Htpy T₁ h' h (f a ⁻¹' cyc p (basin a p))ᶜ (U \ cyc p K)) (d1 : Φ 0 = id)
    (d2 :
      ∀ n ≤ N,
        HomeoOn (Φ n) (F^[n] ⁻¹' U) U ∧
          Φ n '' cyc p K = cyc p K ∧
            ∃ T, Htpy T id (Φ n) (F^[n] ⁻¹' U \ cyc p K) (U \ cyc p K)) :
    ∃ (hh : ℕ → ℕ → ℂ → ℂ) (T : ℕ → ℕ → ℝ × ℂ → ℂ),
      (∀ n ≤ N, ∀ z ∈ (cyc p (basin a p))ᶜ, Φ n (hh n 0 z) = h z) ∧
        (∀ n ≤ N,
            ∀ t ≤ n,
              HomeoOn (hh n t) ((f a)^[t] ⁻¹' cyc p (basin a p))ᶜ
                (F^[n] ⁻¹' U \ F^[t] ⁻¹' cyc p K)) ∧
          (∀ n < N,
              ∀ t ≤ n,
                ∀ z ∈ ((f a)^[t + 1] ⁻¹' cyc p (basin a p))ᶜ,
                  F (hh (n + 1) (t + 1) z) = hh n t (f a z)) ∧
            (∀ n ≤ N,
                ∀ t < n,
                  Htpy (T n t) (hh n t) (hh n (t + 1))
                    ((f a)^[t + 1] ⁻¹' cyc p (basin a p))ᶜ
                    (F^[n] ⁻¹' U \ F^[t] ⁻¹' cyc p K)) ∧
              ∀ n < N,
                ∀ t < n,
                  ∀ s ∈ Icc (0 : ℝ) 1,
                    ∀ z ∈ ((f a)^[t + 2] ⁻¹' cyc p (basin a p))ᶜ,
                      F (T (n + 1) (t + 1) (s, z)) = T n t (s, f a z) :=
  by
  have uD : (⋃ i, DD a p i) = cyc p (basin a p) := un_DD
  have hDc : IsCompact (cyc p (basin a p)) := uD ▸ isCompact_iUnion fun i => hP.compact i
  obtain ⟨hh₀, q⟩ := PlanarPairs.lemma_2_6 H C Mo a1 b1 e ⟨T₁, hT₁⟩ d1 fun n _ hn => d2 n hn
  obtain ⟨hDP, -⟩ := PlanarPairs.basin_inv (NeZero.pos p) Mo
  have h2 : ∀ w ∉ cyc p (basin a p), (f a ⁻¹' { w }).ncard = 2 := fun w hw => two_pre hP hw
  obtain ⟨T₂, R₀⟩ :=
    row_zero (P := f a) (F := F) (D := cyc p (basin a p)) (𝒦 := cyc p K) (V := fun n =>
      F^[n] ⁻¹' U) (N := N) (hh₀ := hh₀) (fun n hn t ht => ((q n hn).2 t ht).1)
      (fun m hm z hz => ((q (m + 1) hm).2 1 (Nat.succ_le_succ (Nat.zero_le m))).2.1 z hz)
      fun m hm => ((q (m + 1) hm).2 1 (Nat.succ_le_succ (Nat.zero_le m))).2.2
  obtain ⟨hh, T, r0, r1, r2, r3, r4⟩ :=
    rows B.toDouble (Height.isProperMap_f a) hDc.isClosed hDP (PlanarPairs.cycle_inv_iter C)
      (PlanarPairs.cycle_value C) h2 (V := fun n => F^[n] ⁻¹' U)
      (fun n => by rw [Function.iterate_succ]; rfl) R₀
  exact
    ⟨hh, T, fun n hn z hz => by rw [r0]; exact (q n hn).1 z hz, r1, r2, r3,
      fun n hn t ht s hs z hz => r4 n hn t ht (s, z) (mk_mem_prod hs hz)⟩

/-- **Theorem 2.5 and Lemma 2.6 for a marked planar pair.** ACCEPTED hypotheses: Schoenflies,
`BasinJordan`; and, for `exists_sides`, the exterior Riemann map and `CollapseFact`. The rest is
proved
from `Marked`. -/
theorem exists_marking (hS : Annul.Schoenflies) (hBJ : BasinJordan) {a : ℂ} {F : ℂ → ℂ}
    {U : Set ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p] {K : ℕ → Set ℂ}
    (H : Height.PlanarPair F U x₀) (C : Height.PrimitiveCycle F U x₀ p K) {N : ℕ} (hN : 1 ≤ N)
        (M : Height.Marked a F U p K N)
    {V W : ZMod p → Set ℂ} {φ Θ φ' Θ' : ZMod p → ℂ → ℂ} (S : Sides a p F x₀ U (Surf.KK K p)
        N V W φ Θ φ' Θ') : ∃ h k hh kk T, Mk a p F U (Surf.KK K p) N h k hh kk T := by
  have Mo := M.model
  obtain ⟨s₀, s₁, hWU, hcell⟩ := S
  have B := s₁.B
  have hC := s₁.C
  have hP := s₀.C
  have uL : (⋃ i, Surf.KK K p i) = cyc p K := un_KK K p
  have uD : (⋃ i, DD a p i) = cyc p (basin a p) := un_DD
  have hUo : IsOpen U := (hcell 0 (by omega)).isOpen
  have hUn : ∀ n, IsOpen (F^[n] ⁻¹' U) := fun n => hUo.preimage (B.cont.iterate n)
  have hKU : ∀ n, cyc p K ⊆ F^[n] ⁻¹' U := fun n z hz => PlanarPairs.cycle_sub C
      (PlanarPairs.cycle_inv_iter C n hz)
  -- Theorem 2.5
  obtain ⟨h, h', a1, a2, a3, b1, -, -, e, T₁, hT₁⟩ := M.first 0 hN
  have a1 : HomeoOn h (cyc p (basin a p))ᶜ (U \ cyc p K) := a1
  have b1 : HomeoOn h' (f a ⁻¹' cyc p (basin a p))ᶜ (F ⁻¹' U \ F ⁻¹' cyc p K) := b1
  have hT₁ : Htpy T₁ h' h (f a ⁻¹' cyc p (basin a p))ᶜ (U \ cyc p K) := hT₁
  have hDc : IsCompact (cyc p (basin a p)) := uD ▸ isCompact_iUnion fun i => hP.compact i
  have hKc : IsCompact (cyc p K) := uL ▸ isCompact_iUnion fun i => hC.compact i
  obtain ⟨k, X₀⟩ := ident_of_homeo hUo (oneEnd_of_cell (hcell 0 (by omega))) hDc hKc (hKU 0) a1 a3
  obtain ⟨k', X₁, -⟩ := X₀.lift (Prim.f_cont a) B.cont (Height.isProperMap_f a).isClosedMap
      B.proper.isClosedMap b1 e
  have X₀' : Ident h k (⋃ i, DD a p i) (⋃ i, Surf.KK K p i) U := by rw [uD, uL]; exact X₀
  have tD : ∀ t, Surf.Tn (f a) (DD a p) t = (f a)^[t] ⁻¹' cyc p (basin a p) :=
      fun t => by rw [← uD]; rfl
  have tE : ∀ t, DT a p t = (f a)^[t] ⁻¹' cyc p (basin a p) := tD
  have tL : ∀ t, Surf.Tn F (Surf.KK K p) t = F^[t] ⁻¹' cyc p K := fun t => by rw [← uL]; rfl
  have hlab : ∀ i, EndTo h (DD a p i) (Surf.KK K p i) := label hS hBJ Mo s₀ s₁ (hWU 0 (by
      omega)) X₀' (h' := h') (k' := k') (U' := F ⁻¹' U) (T := T₁) (by rw [tD, tL]; exact X₁)
      (by rw [tD, uL]; exact hT₁)
    (by rw [tD]; exact e) (hUn 1) (by rw [tL]; exact fun z hz => PlanarPairs.cycle_sub C hz)
  -- the second conclusion
  choose Φ d1 d2 using second_all M
  obtain ⟨hh, T, r0, r1, r2, r3, r4⟩ := exists_rows H C Mo hP B a1 b1 e hT₁ (d1 0 rfl)
      fun n hn => ⟨(d2 n hn).1, (d2 n hn).2.1, _, (d2 n hn).2.2.choose_spec.1⟩
  obtain ⟨hDP, -⟩ := PlanarPairs.basin_inv (NeZero.pos p) Mo
  -- the identifications
  have hK0 : ∀ n, cyc p K ⊆ F^[n] ⁻¹' cyc p K := PlanarPairs.cycle_inv_iter C
  have g0 : ∀ n, n ≤ N → ∃ g : ℂ → ℂ, ContinuousOn g U ∧ MapsTo g U (F^[n] ⁻¹' U)
      ∧ (∀ z ∈ F^[n] ⁻¹' U, g (Φ n z) = z) ∧ (∀ w ∈ U, Φ n (g w) = w) ∧ ∀ z ∈ (cyc p (basin a
      p))ᶜ, g (h z) = hh n 0 z := fun n hn => by
    obtain ⟨⟨c1, c2, g, c3, c4, c5, c6⟩, -, -⟩ := d2 n hn
    refine ⟨g, c3, c4, fun z hz => c5 hz, fun w hw => c6 hw, fun z hz => ?_⟩
    have h1 := (r1 n hn 0 (by omega)).2.1 (show z ∈ ((f a)^[0] ⁻¹' cyc p (basin a p))ᶜ from hz)
    rw [← r0 n hn z hz]; exact c5 h1.1
  have i0' : ∀ n ≤ N, Ident (hh n 0) (fun w => k (Φ n w)) (cyc p (basin a p)) (cyc p K) (F^[n]
      ⁻¹' U) := fun n hn => by
    obtain ⟨g, c3, c4, c5, c6, c7⟩ := g0 n hn
    exact (X₀.pull hUo (hUn n) (hKU 0) (hKU n) (d2 n hn).1.1 (d2 n hn).1.2.1 c3 c4 c5 c6 (d2 n
        hn).2.1).congr c7
  obtain ⟨kk, kk0, hkk⟩ := row_idents (Φ := Φ) B r1 r2 i0'
  have idn : ∀ n ≤ N, ∀ t ≤ n, Ident (hh n t) (kk n t) (DT a p t) (Surf.Tn F (Surf.KK K p) t)
      (F^[n] ⁻¹' U) := fun n hn t ht => by rw [tE, tL]; exact hkk n t hn ht
  -- the ends
  have lab0 : ∀ n ≤ N, ∀ i, EndTo (hh n 0) (DD a p i) (Surf.KK K p i) := fun n hn i O hO hF => by
    obtain ⟨g, c3, c4, c5, c6, c7⟩ := g0 n hn
    obtain ⟨T, hT, O₁, o1, o2, o3⟩ := (d2 n hn).2.2
    exact lab_pull (𝒦 := cyc p K) (Φ := Φ n) (hUn n) (hKU n) (uL ▸ subset_iUnion _ i)
        o1 o2 (fun z hz => by rw [← hT.one _ hz.2]; exact o3 1 i1 _ hz) c5 (fun z hz => (X₀.hm
        hz).2) c7
      (by have := s₀.iso 0 i; rw [Side.Tn0, uD] at this; exact this) (hlab i) O hO hF
  have tot := row_tot (V := fun n => F^[n] ⁻¹' U) hDP hK0 r1 r3
  refine ⟨h, k, hh, kk, T, X₀', hlab, idn, fun n hn t ht i => ?_, fun n hn t ht z hz => r2 n
      hn t ht z (by rw [tE] at hz; exact hz), fun n hn t ht => by rw [tE, tL]; exact r3 n hn t ht,
    fun n hn t ht s hs z hz => r4 n hn t ht s hs z (by rw [tE] at hz; exact hz),
        fun n hn γ hγ hγU => ?_⟩
  · obtain ⟨T', hT'⟩ := PlanarPairs.htpy_of_htp (tot n hn t ht)
    have X := idn n hn 0 (by omega)
    exact same_end s₀ s₁ (hWU n hn) (h := hh n 0) (k := kk n 0) (U := F^[n] ⁻¹' U)
        X (idn n hn t ht) (T := T') (by rw [tD, uL]; exact hT') (lab0 n hn i)
  · obtain ⟨T, hT, O₁, o1, o2, o3⟩ := (d2 n hn).2.2
    have h1 : OHomV U (⋃ i, Surf.KK K p i) γ fun t => Φ n (γ t) := by
      rw [uL]; exact near_id hT o1 o2 o3 (by rw [← uL]; exact hγ) hγU
    rw [kk0 n 0 rfl]
    exact X₀'.dn_ohom h1.symm

end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval Metric

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp Sys Kahn)
open _root_.MLC.Height (basin cyc HomeoOn Outer Htpy)

/-! ## 13. Reading paths of the surface in the model -/

/-- `γ` starts at the hole `E`. The end of `γ` is the start of `flip γ`. -/
def Beg (γ : ℝ → ℂ) (E : Set ℂ) : Prop :=
  ∀ O, IsOpen O → E ⊆ O → ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → γ t ∈ O

/-- `E` is a union of components of `D` that is separated from the others -/
def Iso (E D : Set ℂ) : Prop :=
  E ⊆ D ∧ ∃ O O', IsOpen O ∧ IsOpen O' ∧ E ⊆ O ∧ D \ E ⊆ O' ∧ Disjoint O O'

lemma iso_of_closed {E D : Set ℂ} (h : E ⊆ D) (hE : IsClosed E) (hD : IsClosed (D \ E)) :
    Iso E D :=
  by
  obtain ⟨O, O', h1, h2, h3, h4, h5⟩ := NormalSpace.normal _ _ hE hD disjoint_sdiff_right
  exact ⟨h, O, O', h1, h2, h3, h4, h5⟩

lemma iso_of_open {E D : Set ℂ} (h : E ⊆ D) (hE : IsClosed E) (hD : IsClosed D)
    (hO : ∃ O, IsOpen O ∧ E ⊆ O ∧ O ∩ D ⊆ E) : Iso E D :=
  by
  obtain ⟨O, h1, h2, h3⟩ := hO
  refine iso_of_closed h hE ?_
  have : D \ E = D ∩ Oᶜ :=
    ext fun x =>
      ⟨fun hx => ⟨hx.1, fun h => hx.2 (h3 ⟨h, hx.1⟩)⟩, fun hx =>
        ⟨hx.1, fun h => hx.2 (h2 h)⟩⟩
  rw [this]; exact hD.inter h1.isClosed_compl

lemma Iso.nb {E D O : Set ℂ} (h : Iso E D) (hO : IsOpen O) (hE : E ⊆ O) :
    ∃ O₁ O₂, IsOpen O₁ ∧ IsOpen O₂ ∧ E ⊆ O₁ ∧ O₁ ⊆ O ∧ D ⊆ O₁ ∪ O₂ ∧ Disjoint O₁ O₂ :=
  by
  classical
  obtain ⟨-, A, B, h1, h2, h3, h4, h5⟩ := h
  refine
    ⟨A ∩ O, B, h1.inter hO, h2, subset_inter h3 hE, inter_subset_right, fun x hx => ?_,
      h5.mono_left inter_subset_left⟩
  by_cases h : x ∈ E
  exacts [Or.inl ⟨h3 h, hE h⟩, Or.inr (h4 ⟨hx, h⟩)]

/-- the ends of a path do not change in a homotopy -/
lemma OHtp.stay_unif {E D : Set ℂ} {H : ℝ × ℝ → ℂ} (hH : OHtp D H) (hE : Iso E D) {s₁ : ℝ}
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (h : Beg (fun t => H (s₁, t)) E) :
    ∀ O,
      IsOpen O →
        E ⊆ O → ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, t < δ → H (s, t) ∈ O :=
  fun O hO hF => by
  obtain ⟨O₁, O₂, o1, o2, o3, o4, o5, o6⟩ := hE.nb hO hF
  obtain ⟨δ, d1, d2⟩ := hH.src _ (o1.union o2) o5
  obtain ⟨δ', e1, e2⟩ := h O₁ o1 o3
  refine ⟨min δ 1, by positivity, fun s hs t ht hd => o4 ?_⟩
  have hτ : 0 < min (min δ δ') 1 / 2 := by positivity
  have h1 := min_le_left (min δ δ') 1
  have h2 := min_le_right (min δ δ') 1
  have h3 := min_le_left δ δ'
  have h4 := min_le_right δ δ'
  have hd1 := hd.trans_le (min_le_left _ _)
  have hp : IsPreconnected (H '' (Icc 0 1 ×ˢ Ioo 0 (min δ 1))) :=
    (isPreconnected_Icc.prod isPreconnected_Ioo).image _
      (hH.cont.mono (prod_mono_right (Ioo_subset_Ioo_right (min_le_right _ _))))
  have :=
    hp.subset_left_of_subset_union o1 o2 o6
      (by
        rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        exact
          d2 u hu v ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩
            (hv.2.trans_le (min_le_left _ _)))
  have hne : (H '' (Icc 0 1 ×ˢ Ioo 0 (min δ 1)) ∩ O₁).Nonempty := by
    refine
      ⟨_, ⟨(s₁, min (min δ δ') 1 / 2), ⟨hs₁, hτ, lt_min (by linarith) (by linarith)⟩, rfl⟩,
        e2 _ ⟨hτ, by linarith⟩ (by linarith)⟩
  exact this hne ⟨(s, t), ⟨hs, ht.1, hd⟩, rfl⟩

lemma OHtp.stay {E D : Set ℂ} {H : ℝ × ℝ → ℂ} (hH : OHtp D H) (hE : Iso E D) {s₁ : ℝ}
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (h : Beg (fun t => H (s₁, t)) E) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Beg (fun t => H (s, t)) E := fun O hO hF => by
  obtain ⟨δ, h1, h2⟩ := hH.stay_unif hE hs₁ h O hO hF; exact ⟨δ, h1, h2 s hs⟩

/-- a homotopy of paths with ends at `E`, fewer holes -/
lemma OHtp.narrow {E D : Set ℂ} {H : ℝ × ℝ → ℂ} (hH : OHtp D H) (hE : Iso E D)
    (h : Beg (fun t => H (0, t)) E) (h' : Beg (AlignM.flip fun t => H (0, t)) E) :
    OHtp E H :=
  ⟨hH.cont, fun s hs t ht h => hH.avoid s hs t ht (hE.1 h), hH.stay_unif hE i0 h,
    fun O hO hF =>
    by
    obtain ⟨δ, h1, h2⟩ := hH.flip.stay_unif hE i0 h' O hO hF
    exact ⟨δ, h1, fun s hs t ht hd => by simpa using h2 s hs _ (io ht) hd⟩⟩

lemma OPath.of_beg {E : Set ℂ} {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ioo 0 1))
    (ha : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ E) (h : Beg γ E) (h' : Beg (AlignM.flip γ) E) :
    OPath E γ :=
  ⟨hc, ha, h, fun O hO hF => by
    obtain ⟨δ, h1, h2⟩ := h' O hO hF
    exact ⟨δ, h1, fun t ht hd => by simpa [AlignM.flip] using h2 _ (io ht) hd⟩⟩

lemma Beg.congr {γ γ' : ℝ → ℂ} {E : Set ℂ} (h : Beg γ E)
    (e : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = γ' t) : Beg γ' E := fun O hO hF => by
  obtain ⟨δ, h1, h2⟩ := h O hO hF; exact ⟨δ, h1, fun t ht hd => e t ht ▸ h2 t ht hd⟩

lemma Beg.mono {γ : ℝ → ℂ} {E E' : Set ℂ} (h : Beg γ E) (hE : E ⊆ E') : Beg γ E' :=
  fun O hO hF => h O hO (hE.trans hF)

lemma OHom.beg {E D : Set ℂ} {γ δ : ℝ → ℂ} (h : OHom D γ δ) (hE : Iso E D) (h0 : Beg γ E) :
    Beg δ E := by
  obtain ⟨H, h1, h2, h3⟩ := h
  exact (h1.stay hE i0 (h0.congr fun t ht => (h2 t ht).symm) i1).congr h3

lemma beg_op {x : C(I, ℂ)} {E : Set ℂ} (h : x 0 ∈ E) : Beg (op x) E := fun O hO hF =>
  by
  have h1 : op x ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    (op_cont x).continuousAt.preimage_mem_nhds (hO.mem_nhds (by rw [op_zero]; exact hF h))
  obtain ⟨δ, d1, d2⟩ := Metric.mem_nhds_iff.1 h1
  exact
    ⟨δ, d1, fun t ht hd =>
      d2 (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact hd)⟩

/-- a landed path that starts at `E` lands on `E` -/
lemma beg_land {x : C(I, ℂ)} {E D : Set ℂ} (hE : Iso E D) (hx : x 0 ∈ D)
    (h : Beg (op x) E) : x 0 ∈ E := by
  classical
  by_contra h0
  obtain ⟨-, O, O', o1, o2, o3, o4, o5⟩ := hE
  obtain ⟨δ, d1, d2⟩ := h O o1 o3
  obtain ⟨δ', e1, e2⟩ := beg_op (E := D \ E) ⟨hx, h0⟩ O' o2 o4
  have h1 : 0 < min (min δ δ') 1 / 2 := by positivity
  have h2 := min_le_left (min δ δ') 1
  have h3 := min_le_right (min δ δ') 1
  have h4 := min_le_left δ δ'
  have h5 := min_le_right δ δ'
  exact
    disjoint_left.1 o5 (d2 (min (min δ δ') 1 / 2) ⟨h1, by linarith⟩ (by linarith))
      (e2 _ ⟨h1, by linarith⟩ (by linarith))

/--
if `h` takes the end at `E` to the end at `L`, its inverse takes the end at `L` to the end at `E`
-/
lemma label_dn {h k : ℂ → ℂ} {D 𝒦 U E L : Set ℂ} (X : Ident h k D 𝒦 U) {φ Θ φ' Θ' : ℂ → ℂ}
    (A : Ann E φ Θ) (A' : Ann L φ' Θ') (hE : Iso E D)
    (hU : ∃ O, IsOpen O ∧ L ⊆ O ∧ O ∩ 𝒦 ⊆ L ∧ O ⊆ U) (hL : L ⊆ 𝒦) (he : EndTo h E L) :
    EndTo k L E := fun O hO hF =>
  by
  obtain ⟨O₁, O₂, o1, o2, o3, o4, o5, o6⟩ := hE.nb hO hF
  obtain ⟨W, w1, w2, w3⟩ := X.dn _ (o1.union o2) o5
  obtain ⟨V, v1, v2, v3, v4⟩ := hU
  obtain ⟨ρ, r1, r2⟩ := A'.thin (W ∩ V) (w1.inter v1) (subset_inter (hL.trans w2) v2)
  obtain ⟨Q, q1, q2, q3⟩ := A'.nbhd ρ r1
  have hr : ∀ w ∈ ring ρ, φ' w ∈ U \ 𝒦 := fun w hw =>
    ⟨v4 (r2 w hw.1 hw.2).2, fun h => A'.φn w hw.1 (v3 ⟨(r2 w hw.1 hw.2).2, h⟩)⟩
  have hu : ∀ z ∈ Q \ L, z ∈ φ' '' ring ρ := fun z hz =>
    ⟨_, ⟨A'.Θn z hz.2, q3 z hz⟩, A'.φΘ z hz.2⟩
  have hc : IsPreconnected (k '' (φ' '' ring ρ)) :=
    ((ring_conn ρ).image _ (A'.φc.mono fun w hw => hw.1)).image _
      (X.kc.mono (by rintro _ ⟨w, hw, rfl⟩; exact hr w hw))
  have hs : k '' (φ' '' ring ρ) ⊆ O₁ ∪ O₂ := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact w3 _ ⟨⟨(r2 w hw.1 hw.2).1, (hr w hw).1⟩, (hr w hw).2⟩
  have := hc.subset_left_of_subset_union o1 o2 o6 hs
  have hne : (k '' (φ' '' ring ρ) ∩ O₁).Nonempty := by
    obtain ⟨B, b1, b2, b3⟩ := he Q q1 q2
    obtain ⟨-, A₁, A₂, a1, a2, a3, a4, a5⟩ := hE
    obtain ⟨σ', s1, s2⟩ :=
      A.thin (B ∩ O₁ ∩ A₁) ((b1.inter o1).inter a1) (subset_inter (subset_inter b2 o3) a3)
    obtain ⟨c, c1, c2⟩ := exists_between s1
    have hn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h1 := s2 (c : ℂ) (by rw [hn]; exact c1) (by rw [hn]; exact c2)
    have h2 := A.φn (c : ℂ) (by rw [hn]; exact c1)
    have h3 : φ c ∉ D := fun h => disjoint_left.1 a5 h1.2 (a4 ⟨h, h2⟩)
    refine
      ⟨φ c, ⟨h (φ c), hu _ ⟨b3 _ ⟨h1.1.1, h2⟩, fun h => (X.hm h3).2 (hL h)⟩, X.kh _ h3⟩,
        h1.1.2⟩
  exact ⟨Q, q1, q2, fun z hz => o4 (this hne (mem_image_of_mem k (hu z hz)))⟩

/-- open paths can be landed, in exactly one way up to homotopy -/
structure Lands (D : Set ℂ) : Prop where
  land : ∀ γ, OPath D γ → ∃ a : C(I, ℂ), Proper D a ∧ OHom D γ (op a)
  uniq : ∀ a b : C(I, ℂ), Proper D a → Proper D b → OHom D (op a) (op b) → Hom D a b

lemma lands (hS : Annul.Schoenflies) (hBJ : BasinJordan) {a : ℂ} {p : ℕ} [NeZero p]
    (Mo : Height.Model a p) (hC : Surf.Cyc (f a) 0 (DD a p)) (t : ℕ) : Lands (DT a p t) :=
  by
  obtain ⟨g, Δ⟩ := exists_disks hS hBJ Mo
  obtain ⟨C, tC, N, e, θ, r, X⟩ := Δ.collar
  have Γ := cov_iter' (double_f a) hC t
  exact ⟨fun γ hγ => Γ.land X hγ, fun a b ha hb h => Γ.hom_of_ohom X ha hb h⟩

/--
**The class of `γ` in the model.** `x` represents, in the sense of `AmpFinal`, the image under `k`
of the path `γ` of the surface.
-/
structure Rd (k : ℂ → ℂ) (D : Set ℂ) (γ : ℝ → ℂ) (x : C(I, ℂ)) : Prop where
  proper : Proper D x
  hom : OHom D (fun t => k (γ t)) (op x)

namespace Rd
variable {h k : ℂ → ℂ} {D 𝒦 U : Set ℂ} {γ γ' : ℝ → ℂ} {x x' : C(I, ℂ)}

lemma exists_ (X : Ident h k D 𝒦 U) (L : Lands D) (hγ : OPath 𝒦 γ)
    (hU : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U) : ∃ x, Rd k D γ x := by
  obtain ⟨x, h1, h2⟩ := L.land _ (X.dn_path hγ hU); exact ⟨x, h1, h2⟩

/-- homotopic paths have the same class -/
lemma same (X : Ident h k D 𝒦 U) (L : Lands D) (e : OHomV U 𝒦 γ γ') (hx : Rd k D γ x)
    (hx' : Rd k D γ' x') : Hom D x x' :=
  L.uniq _ _ hx.proper hx'.proper ((hx.hom.symm.trans (X.dn_ohom e)).trans hx'.hom)

lemma congr (X : Ident h k D 𝒦 U) (e : OHomV U 𝒦 γ γ') (hx : Rd k D γ x) : Rd k D γ' x :=
  ⟨hx.proper, (X.dn_ohom e).symm.trans hx.hom⟩

/-- ... and conversely: the identification is injective on classes -/
lemma back (X : Ident h k D 𝒦 U) (hγ : OPath 𝒦 γ) (hU : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U)
    (hγ' : OPath 𝒦 γ') (hU' : ∀ t ∈ Ioo (0 : ℝ) 1, γ' t ∈ U) (hx : Rd k D γ x)
    (hx' : Rd k D γ' x') (e : Hom D x x') : OHomV U 𝒦 γ γ' :=
  (X.up_ohom ((hx.hom.trans (_root_.MLC.AlignM.Hom.ohom e)).trans hx'.hom.symm)).congr
    (fun t ht => X.hk _ ⟨hU t ht, hγ.avoid t ht⟩) fun t ht =>
    X.hk _ ⟨hU' t ht, hγ'.avoid t ht⟩

lemma rev (hx : Rd k D γ x) : Rd k D (flip γ) (revp x) :=
  ⟨hx.proper.revp,
    hx.hom.flip.congr (fun _ _ => rfl) fun _ ht => (op_revp x ⟨ht.1.le, ht.2.le⟩).symm⟩

end Rd

/-! ## 14. The marking on classes of paths, at all times -/

namespace Mk
variable {a : ℂ} {p : ℕ} [NeZero p] {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {L : ZMod p → Set ℂ}
  {N : ℕ} {h k : ℂ → ℂ} {hh kk : ℕ → ℕ → ℂ → ℂ} {T : ℕ → ℕ → ℝ × ℂ → ℂ}
  (M : Mk a p F U L N h k hh kk T)
include M

omit [NeZero p] M in
lemma it_DT {s t : ℕ} (hs : s ≤ t) (z : ℂ) : (f a)^[s] z ∈ DT a p (t - s) ↔ z ∈ DT a p t := by
  simp only [DT, Surf.Tn, mem_preimage, ← Function.iterate_add_apply, Nat.sub_add_cancel hs]

omit [NeZero p] M in
lemma it_Tn {s t : ℕ} (hs : s ≤ t) (z : ℂ) : F^[s] z ∈ Surf.Tn F L (t - s) ↔ z ∈ Surf.Tn F L t := by
  simp only [Surf.Tn, mem_preimage, ← Function.iterate_add_apply, Nat.sub_add_cancel hs]

omit [NeZero p] M in
lemma it_U {s n : ℕ} (hs : s ≤ n) (z : ℂ) : F^[s] z ∈ F^[n - s] ⁻¹' U ↔ z ∈ F^[n] ⁻¹' U := by
  simp only [mem_preimage, ← Function.iterate_add_apply, Nat.sub_add_cancel hs]

omit [NeZero p] in
/-- **`F^s` corresponds to `P^s`**: `F^s ∘ h_{n,t} = h_{n-s,t-s} ∘ P^s` -/
lemma nat {n t : ℕ} (hn : n ≤ N) (ht : t ≤ n) :
    ∀ s ≤ t, ∀ z ∉ DT a p t, F^[s] (hh n t z) = hh (n - s) (t - s) ((f a)^[s] z) := fun s =>
  by
  induction s with
  | zero => exact fun _ z _ => rfl
  | succ s ih =>
    intro hs z hz
    have h1 :=
      M.step (n - (s + 1)) (by omega) (t - (s + 1)) (by omega) ((f a)^[s] z)
        (by rw [show t - (s + 1) + 1 = t - s by omega, it_DT (by omega)]; exact hz)
    rw [show n - (s + 1) + 1 = n - s by omega, show t - (s + 1) + 1 = t - s by omega] at h1
    rw [Function.iterate_succ_apply', ih (by omega) z hz, h1, Function.iterate_succ_apply']

omit [NeZero p] in
lemma natk {n t : ℕ} (hn : n ≤ N) (ht : t ≤ n) {s : ℕ} (hs : s ≤ t) {w : ℂ}
    (hw : w ∈ F^[n] ⁻¹' U) (hw' : w ∉ Surf.Tn F L t) :
    (f a)^[s] (kk n t w) = kk (n - s) (t - s) (F^[s] w) :=
  by
  have h1 := (M.idn n hn t ht).km ⟨hw, hw'⟩
  conv_rhs => rw [← (M.idn n hn t ht).hk w ⟨hw, hw'⟩, M.nat hn ht s hs _ h1]
  exact
    ((M.idn (n - s) (by omega) (t - s) (by omega)).kh _ fun h => h1 ((it_DT hs _).1 h)).symm

omit [NeZero p] in
/--
the class of `F^s ∘ γ` at time `t - s` is the image under `P^s` of the class of `γ` at time `t`
-/
theorem push {n t : ℕ} (hn : n ≤ N) (ht : t ≤ n) {s : ℕ} (hs : s ≤ t) {γ : ℝ → ℂ}
    (hγ : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ Surf.Tn F L t)
    (hU : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ F^[n] ⁻¹' U) {x : C(I, ℂ)}
    (hx : Rd (kk n t) (DT a p t) γ x) :
    Rd (kk (n - s) (t - s)) (DT a p (t - s)) (fun u => F^[s] (γ u))
      ((⟨(f a)^[s], (Prim.f_cont a).iterate s⟩ : C(ℂ, ℂ)).comp x) :=
  by
  have e : (f a)^[s] ⁻¹' DT a p (t - s) = DT a p t := ext fun z => it_DT hs z
  obtain ⟨h1, h2⟩ := hx
  rw [← e] at h1 h2
  exact
    ⟨h1,
      (h2.push ((Prim.f_cont a).iterate s)).congr
        (fun u hu => M.natk hn ht hs (hU u hu) (hγ u hu)) fun _ _ => rfl⟩

variable {V W : ZMod p → Set ℂ} {φ Θ φ' Θ' : ZMod p → ℂ → ℂ}
  (S : Sides a p F x₀ U L N V W φ Θ φ' Θ')
include S

omit M in
lemma isoD (t : ℕ) (i : ZMod p) : Iso (DD a p i) (DT a p t) :=
  iso_of_open (S.s₀.sub_Tn t i) (S.s₀.C.compact i).isClosed
    ((isClosed_iUnion_of_finite fun i => (S.s₀.C.compact i).isClosed).preimage
      ((Prim.f_cont a).iterate t))
    (S.s₀.iso t i)

omit M in
lemma isoT (t : ℕ) : Iso (DT a p t) (DT a p (t + 1)) :=
  by
  have hc : ∀ t, IsClosed (DT a p t) := fun t =>
    (isClosed_iUnion_of_finite fun i => (S.s₀.C.compact i).isClosed).preimage
      ((Prim.f_cont a).iterate t)
  have hs : DT a p t ⊆ DT a p (t + 1) := fun z hz =>
    by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (show (f a)^[t] z ∈ ⋃ i, DD a p i from hz)
    refine mem_iUnion.2 ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply']; exact S.s₀.C.maps hi
  refine iso_of_closed hs (hc t) ?_
  have := (rest_closed S.s₀.B S.s₀.C S.s₀.N 1).preimage ((Prim.f_cont a).iterate t)
  convert this using 1
  ext z
  simp only [Set.mem_sdiff, mem_preimage, DT, Surf.Tn, Function.iterate_succ_apply',
    Function.iterate_one]

/-- `k_{n,t}` takes the end at `K_i` to the end at `D_i` -/
lemma labk {n t : ℕ} (hn : n ≤ N) (ht : t ≤ n) (i : ZMod p) :
    EndTo (kk n t) (L i) (DD a p i) :=
  by
  obtain ⟨O, o1, o2, o3⟩ := S.s₁.iso t i
  exact
    label_dn (M.idn n hn t ht) (S.s₀.A i) (S.s₁.A i) (isoD S t i)
      ⟨O ∩ W i, o1.inter (S.s₁.N.cell i).isOpen, subset_inter o2 (S.s₁.N.sub i), fun z hz =>
        o3 ⟨hz.1.1, hz.2⟩, inter_subset_right.trans (S.WU n hn i)⟩
      (S.s₁.sub_Tn t i) (M.labn n hn t ht i)

lemma beg_kk {n t : ℕ} (hn : n ≤ N) (ht : t ≤ n) {γ : ℝ → ℂ}
    (hγ : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ Surf.Tn F L t) {i : ZMod p} (h : Beg γ (L i)) :
    Beg (fun u => kk n t (γ u)) (DD a p i) := fun O hO hF =>
  by
  obtain ⟨O', o1, o2, o3⟩ := M.labk S hn ht i O hO hF
  obtain ⟨δ, d1, d2⟩ := h O' o1 o2
  exact ⟨δ, d1, fun u hu hd => o3 _ ⟨d2 u hu hd, fun h => hγ u hu (S.s₁.sub_Tn t i h)⟩⟩

/-- **`K_i` goes to `D_i`**: the class of a path that starts at `K_i` starts at `D_i` -/
theorem start {n t : ℕ} (hn : n ≤ N) (ht : t ≤ n) {γ : ℝ → ℂ}
    (hγ : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ Surf.Tn F L t) {x : C(I, ℂ)}
    (hx : Rd (kk n t) (DT a p t) γ x) {i : ZMod p} (h : Beg γ (L i)) : x 0 ∈ DD a p i :=
  beg_land (isoD S t i) hx.proper.1 (hx.hom.beg (isoD S t i) (M.beg_kk S hn ht hγ h))

/-- a path of `Uₙ \ 𝒦` starts at one of the `K_i` -/
lemma comp0 (hL : Lands (DT a p 0)) {n : ℕ} (hn : n ≤ N) {γ : ℝ → ℂ}
    (hγ : OPath (⋃ i, L i) γ) (hU : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ F^[n] ⁻¹' U) :
    ∃ i, Beg γ (L i) := by
  have X := M.idn n hn 0 (Nat.zero_le _)
  obtain ⟨x, h1, h2⟩ := Rd.exists_ X hL hγ hU
  obtain ⟨i, hi⟩ := mem_iUnion.1 (show x 0 ∈ ⋃ i, DD a p i from h1.1)
  have h3 := h2.symm.beg (isoD S 0 i) (beg_op hi)
  refine ⟨i, fun O hO hF => ?_⟩
  obtain ⟨O', o1, o2, o3⟩ := M.labn n hn 0 (Nat.zero_le _) i O hO hF
  obtain ⟨δ, d1, d2⟩ := h3 O' o1 o2
  refine ⟨δ, d1, fun u hu hd => ?_⟩
  have h4 := X.km ⟨hU u hu, hγ.avoid u hu⟩
  rw [← X.hk _ ⟨hU u hu, hγ.avoid u hu⟩]
  exact o3 _ ⟨d2 u hu hd, fun h => h4 (S.s₀.sub_Tn 0 i h)⟩

omit [NeZero p] S in
/-- the homotopies of Lemma 2.6 are compatible with the maps -/
lemma natT {m : ℕ} :
    ∀ t,
      m + 1 + t ≤ N →
        ∀ s ∈ Icc (0 : ℝ) 1,
          ∀ z ∉ DT a p (t + 1),
            F^[t] (T (m + 1 + t) t (s, z)) = T (m + 1) 0 (s, (f a)^[t] z) :=
  fun t => by
  induction t with
  | zero => exact fun _ s _ z _ => rfl
  | succ t ih =>
    intro ht s hs z hz
    have h1 := M.eT (m + 1 + t) (by omega) t (by omega) s hs z hz
    have h2 : f a z ∉ DT a p (t + 1) := hz
    rw [Function.iterate_succ_apply, show m + 1 + (t + 1) = m + 1 + t + 1 by omega, h1,
      ih (by omega) s hs _ h2, Function.iterate_succ_apply]

/-- **The first half of the proof of Lemma 4.1, for one path**: a path between components of
`F^{-t}(𝒦)` that avoids `F^{-t-1}(𝒦)` has the same class at time `t` as at time `t + 1`. This is
where the
filling argument after Lemma 2.6 and the homotopy `h_{n,t} ≃ h_{n,t+1}` in `Uₙ \ F^{-t}(𝒦)` are
used. -/
theorem fill_step (hM : Malnormal) (hp : 2 ≤ p) (hL : ∀ t, Lands (DT a p t)) {n t : ℕ}
    (hn : n ≤ N) (ht : t < n) {γ : ℝ → ℂ} (hγ : OPath (Surf.Tn F L t) γ) (hγ' : ∀ u ∈ Ioo (0 : ℝ)
    1, γ u ∉ Surf.Tn F L (t + 1))
    (hU : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ F^[n] ⁻¹' U) {x : C(I, ℂ)} (hx : Rd (kk n (t + 1))
        (DT a p (t + 1)) γ x) : Rd (kk n t) (DT a p t) γ x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + t := ⟨n - t - 1, by omega⟩
  have X₁ := M.idn _ hn (t + 1) (by omega)
  have X₀ := M.idn _ hn t (by omega)
  have e1 : m + 1 + t - t = m + 1 := by omega
  have e2 : t + 1 - t = 1 := by omega
  set β : ℝ → ℂ := fun u => kk (m + 1 + t) (t + 1) (γ u) with hβ
  have βn : ∀ u ∈ Ioo (0 : ℝ) 1, β u ∉ DT a p (t + 1) := fun u hu => X₁.km ⟨hU u hu, hγ' u hu⟩
  have βh : ∀ u ∈ Ioo (0 : ℝ) 1, hh (m + 1 + t) (t + 1) (β u) = γ u := fun u hu => X₁.hk _ ⟨hU u
      hu, hγ' u hu⟩
  have βc : ContinuousOn β (Ioo 0 1) := X₁.kc.comp hγ.cont fun u hu => ⟨hU u hu, hγ' u hu⟩
  have βe : ∀ u ∈ Ioo (0 : ℝ) 1, (f a)^[t] (β u) = kk (m + 1) 1 (F^[t] (γ u)) := fun u hu => by
    have := M.natk hn (by omega : t + 1 ≤ m + 1 + t) (by omega : t ≤ t + 1) (hU u hu) (hγ' u hu)
    rwa [e1, e2] at this
  -- the image under `F^t`
  have hq : OPath (⋃ i, L i) fun u => F^[t] (γ u) := OPath.push (F := ⋃ i, L i) (G := F^[t])
      (S.s₁.B.cont.iterate t) hγ
  have qU : ∀ u ∈ Ioo (0 : ℝ) 1, F^[t] (γ u) ∈ F^[m + 1] ⁻¹' U := fun u hu => by
      have := (it_U (by omega : t ≤ m + 1 + t) (γ u)).2 (hU u hu); rwa [e1] at this
  have q1 : ∀ u ∈ Ioo (0 : ℝ) 1, F^[t] (γ u) ∉ Surf.Tn F L 1 := fun u hu h => hγ' u hu ((it_Tn (by
      omega : t ≤ t + 1) (γ u)).1 (by rw [e2]; exact h))
  obtain ⟨i, hi⟩ := M.comp0 S (hL 0) (by omega : m + 1 ≤ N) hq qU
  obtain ⟨j, hj⟩ := M.comp0 S (hL 0) (by omega : m + 1 ≤ N) hq.flip fun u hu => qU _ (io hu)
  have bi : Beg (fun u => (f a)^[t] (β u)) (DD a p i) := (M.beg_kk S (by omega : m + 1 ≤ N)
      (by omega : 1 ≤ m + 1) q1 hi).congr fun u hu => (βe u hu).symm
  have bj : Beg (flip fun u => (f a)^[t] (β u)) (DD a p j) := (M.beg_kk S (by omega : m + 1 ≤ N)
      (by omega : 1 ≤ m + 1) (fun u hu => q1 _ (io hu)) hj).congr fun u hu => (βe _ (io hu)).symm
  have b1 : ∀ u ∈ Ioo (0 : ℝ) 1, (f a)^[t] (β u) ∉ Surf.Tn (f a) (DD a p) 1 := fun u hu h => βn u
      hu ((it_DT (by omega : t ≤ t + 1) (β u)).1 (by rw [e2]; exact h))
  have hTT := M.hT (m + 1) (by omega) 0 (by omega)
  obtain ⟨c, hc, G, g1, g2, g3, g4, g5⟩ := fill S.s₀ S.s₁ (S.WU (m + 1) (by omega))
      hM hp (S.cell (m + 1) (by omega)) (M.idn (m + 1) (by omega) 0 (by omega)) (n := 1) (h' :=
      hh (m + 1) 1)
    (M.idn (m + 1) (by omega) 1 (by omega)).hc (rev_htpy hTT) (M.labn (m + 1) (by omega)
        0 (by omega)) (M.labn (m + 1) (by omega) 1 (by omega))
    (((Prim.f_cont a).iterate t).comp_continuousOn βc) b1 bi fun O hO hF => by
      obtain ⟨δ, d1, d2⟩ := bj O hO hF; exact ⟨δ, d1,
        fun u hu hd => by simpa [AlignM.flip] using d2 _ (io hu) hd⟩
  have sl : ∀ {u}, u ∈ Ioo (0 : ℝ) 1 → slow c u ∈ Ioo (0 : ℝ) 1 := fun hu => (slow_bd hc hu).1
  -- lift it
  have Γ := cov_iter' S.s₁.B S.s₁.C t
  have Tn0' : Surf.Tn F L t = F^[t] ⁻¹' ⋃ i, L i := rfl
  obtain ⟨Λ, l1, l2, l3⟩ := Γ.lift_ohtp g1 (γ := fun u => γ (slow c u)) (hγ.cont.comp (slow_cont
      c).continuousOn fun u hu => sl hu) fun u hu => by
    have h1 := M.nat hn (by omega : t + 1 ≤ m + 1 + t) t (by omega) _ (βn _ (sl hu))
    rw [e1, e2, βh _ (sl hu)] at h1
    rw [h1]; exact (g3 u hu).symm
  have hz := βn _ ih
  have mid : ∀ s ∈ Icc (0 : ℝ) 1, Λ (s, 1 / 2) = T (m + 1 + t) t (1 - s, β (1 / 2)) := by
    have hTn := M.hT _ hn t ht
    have hTc := hTn.cont
    have m1 : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2],
        by linarith [hs.1]⟩
    refine Γ.uniq isPreconnected_Icc (l1.cont.comp (by fun_prop) fun s hs => ⟨hs, ih⟩)
        (hTc.comp (by fun_prop) fun s hs => mk_mem_prod (m1 s hs) hz) (fun s hs => ?_)
        (fun s hs => l1.avoid s hs _ ih) i0 ?_
    · rw [M.natT (m := m) t hn _ (m1 s hs) _ hz]
      exact (l2 (s, 1 / 2) ⟨hs, ih⟩).trans (g5 s hs)
    · rw [l3 _ ih, sub_zero, hTn.one _ hz, βh _ ih, slow_half]
  have fin : ∀ u ∈ Ioo (0 : ℝ) 1, Λ (1, u) = hh (m + 1 + t) t (β (slow c u)) := by
    have hTn := M.hT _ hn t ht
    have hs : DT a p t ⊆ DT a p (t + 1) := (isoT S t).1
    have βn' : ∀ u ∈ Ioo (0 : ℝ) 1, β u ∉ DT a p t := fun u hu h => βn u hu (hs h)
    refine Γ.uniq isPreconnected_Ioo (l1.slice i1).cont (X₀.hc.comp (βc.comp (slow_cont
        c).continuousOn fun u hu => sl hu) fun u hu => βn' _ (sl hu)) (fun u hu => ?_)
        (fun u hu => l1.avoid 1 i1 u hu) ih ?_
    · have h1 := M.nat hn (by omega : t ≤ m + 1 + t) t le_rfl _ (βn' _ (sl hu))
      rw [e1, Nat.sub_self] at h1
      rw [h1]; exact (l2 (1, u) ⟨i1, hu⟩).trans (g4 u hu)
    · rw [mid 1 i1, sub_self, hTn.zero _ hz, slow_half]
  have e3 : OHomV (F^[m + 1 + t] ⁻¹' U) (Surf.Tn F L t) γ fun u => hh (m + 1 + t) t (β (slow c u))
      := by
    obtain ⟨Ψ, s1, s2, s3, s4, -⟩ := slow_hom hγ hU hc
    refine OHomV.trans ⟨Ψ, s1, s2, s3, s4⟩ ⟨Λ, l1, fun s hs u hu => ?_, l3, fin⟩
    refine (it_U (by omega : t ≤ m + 1 + t) _).1 ?_
    rw [e1, l2 (s, u) ⟨hs, hu⟩]; exact g2 s hs u hu
  -- and in the model
  have hs : DT a p t ⊆ DT a p (t + 1) := (isoT S t).1
  have Γ' := cov_iter' S.s₀.B S.s₀.C t
  have up : ∀ {δ : ℝ → ℂ} {i}, Beg (fun u => (f a)^[t] (δ u)) (DD a p i) → Beg δ (DT a p t) :=
      fun {δ i} hδ O hO hF => by
    obtain ⟨W', w1, w2, w3⟩ := Γ'.small hO hF
    obtain ⟨d, d1, d2⟩ := hδ W' w1 ((subset_iUnion (DD a p) i).trans w2)
    exact ⟨d, d1, fun u hu hd => w3 (d2 u hu hd)⟩
  have βs := up bi
  have βt : Beg (flip β) (DT a p t) := up bj
  have βO : OPath (DT a p t) β := OPath.of_beg βc (fun u hu h => βn u hu (hs h)) βs βt
  obtain ⟨Ξ, x1, x2, x3⟩ := hx.hom
  have x4 : OHom (DT a p t) β (op x) := ⟨Ξ, x1.narrow (isoT S t) (βs.congr fun u hu => (x2 u
      hu).symm) (βt.congr fun u hu => (x2 _ (io hu)).symm), x2, x3⟩
  obtain ⟨Ψ, s1, -, s3, s4, -⟩ := slow_hom βO (V := univ) (fun _ _ => trivial) hc
  refine ⟨⟨beg_land (isoT S t) hx.proper.1 (hx.hom.beg (isoT S t) βs), ?_, fun u h0 h1 h =>
      hx.proper.2.2 u h0 h1 (hs h)⟩, ?_⟩
  · have h1 := beg_land (x := revp x) (isoT S t) hx.proper.revp.1 (hx.rev.hom.beg (isoT S t) βt)
    simpa using h1
  · refine ((X₀.dn_ohom e3).congr (fun _ _ => rfl) fun u hu => X₀.kh _ fun h => βn _ (sl hu)
      (hs h)).trans ?_
    exact (OHom.symm ⟨Ψ, s1, s3, s4⟩).trans x4

omit [NeZero p] M in
lemma subT (t : ℕ) : Surf.Tn F L t ⊆ Surf.Tn F L (t + 1) := fun z hz => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (show F^[t] z ∈ ⋃ i, L i from hz)
  refine mem_iUnion.2 ⟨i + 1, ?_⟩
  rw [Function.iterate_succ_apply']; exact S.s₁.C.maps hi

/--
**Filling the disks that are not in the domain any more**, several steps at once: for `s = 0` this
is the filling argument after Lemma 2.6 itself. A path between components of `F^{-s}(𝒦)` that
avoids
`F^{-t}(𝒦)` has the same class at time `s` as at time `t`. -/
theorem fill_all (hM : Malnormal) (hp : 2 ≤ p) (hL : ∀ t, Lands (DT a p t)) {n s : ℕ}
    (hn : n ≤ N) {γ : ℝ → ℂ} (hγ : OPath (Surf.Tn F L s) γ)
    (hU : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ F^[n] ⁻¹' U) {x : C(I, ℂ)} :
    ∀ j,
      s + j ≤ n →
        (∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ Surf.Tn F L (s + j)) →
          Rd (kk n (s + j)) (DT a p (s + j)) γ x → Rd (kk n s) (DT a p s) γ x :=
  fun j => by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih =>
    intro hj hγ' hx
    have h1 : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ Surf.Tn F L (s + j) := fun u hu h =>
      hγ' u hu (subT S _ h)
    have h2 : ∀ j, Surf.Tn F L s ⊆ Surf.Tn F L (s + j) := fun j => by
      induction j with
      | zero => exact Subset.rfl
      | succ j ih => exact ih.trans (subT S _)
    exact
      ih (by omega) h1
        (M.fill_step S hM hp hL hn (by omega)
          ⟨hγ.cont, h1, fun O hO hF => hγ.src O hO ((h2 j).trans hF), fun O hO hF =>
            hγ.tgt O hO ((h2 j).trans hF)⟩
          hγ' hU hx)

end Mk

end MLC.AlignM
end

noncomputable section
open Set Filter Topology unitInterval Metric

namespace MLC.AlignM
open AmpFinal (Proper Hom Dj Trivial revp Sys Kahn)
open _root_.MLC.Height (basin cyc HomeoOn Outer Htpy)

/-! ## 15. Embedded landings at all times, and the marking of the canonical arcs -/

lemma cv_interior {a : ℂ} {p : ℕ} [NeZero p] (Mo : Height.Model a p) (m : ℕ) :
    (f a)^[m] 0 ∈ interior (⋃ i, DD a p i) :=
  by
  have hp := NeZero.pos p
  have h1 : (f a)^[m] 0 = (f a)^[m % p] 0 := by
    conv_lhs =>
      rw [← Nat.mod_add_div m p, Function.iterate_add_apply, Function.iterate_mul,
        Function.iterate_fixed Mo.per]
  have h2 := Nat.mod_lt m hp
  refine
    mem_interior.2
      ⟨UU a p (m % p), fun z hz => ?_, (BB_open Mo.per h2).connectedComponentIn,
        h1 ▸ mem_connectedComponentIn (cen_mem Mo.per _)⟩
  rw [un_DD]
  exact mem_iUnion₂.2 ⟨m % p, h2, subset_closure hz⟩

section Lift
variable {G : ℂ → ℂ} {F N : Set ℂ} {C : Type*} [TopologicalSpace C] {e : C × ℝ → ℂ}
  {θ : ℂ → C} {r : ℂ → ℝ}

/-- homotopy lifting with any parameter space -/
lemma lift_par {A Y : Set ℂ} (hG : IsCoveringMapOn G Y) {H : ℝ × ℂ → ℂ}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ A)) (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, H (s, x) ∈ Y)
    (h0 : ∀ x ∈ A, G x = H (0, x)) :
    ∃ L : ℝ × ℂ → ℂ,
      ContinuousOn L (Icc 0 1 ×ˢ A) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, G (L (s, x)) = H (s, x)) ∧ ∀ x ∈ A, L (0, x) = x :=
  by
  classical
  have cov : IsCoveringMap (Y.restrictPreimage G) := hG.isCoveringMap_restrictPreimage
  let h : C(I × A, Y) :=
    ⟨fun q => ⟨H (q.1.val, q.2.val), ha _ q.1.property _ q.2.property⟩,
      Continuous.subtype_mk (hH.comp_continuous (by fun_prop) fun q => ⟨q.1.property,
          q.2.property⟩) _⟩
  have hlY : ∀ x : A, x.val ∈ G ⁻¹' Y := fun x => by
    rw [mem_preimage, h0 _ x.property]
    exact ha _ i0 _ x.property
  let l : C(A, G ⁻¹' Y) :=
    ⟨fun x => ⟨x.val, hlY x⟩, Continuous.subtype_mk continuous_subtypeVal hlY⟩
  have H0 : ∀ a, h (0, a) = Y.restrictPreimage G (l a) := fun a =>
    Subtype.ext (h0 a.val a.property).symm
  set M := cov.liftHomotopy h l H0
  have M1 := cov.liftHomotopy_lifts h l H0
  have M2 := cov.liftHomotopy_zero h l H0
  let L : ℝ × ℂ → ℂ := fun q =>
    if h : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ A then (M (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)).val else 0
  have e : ∀ q (h : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ A), L q = (M (⟨q.1, h.1⟩, ⟨q.2, h.2⟩)).val :=
    fun q h => dite_eq_left h
  refine ⟨L, ?_, fun s hs x hx => ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have :
      Continuous fun q : (Icc (0 : ℝ) 1 ×ˢ A : Set (ℝ × ℂ)) =>
        (M (⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩)).val :=
      by fun_prop
    convert this with q
    exact e _ q.property
  · rw [e (s, x) ⟨hs, hx⟩]; exact congrArg Subtype.val (congrFun M1 (⟨s, hs⟩, ⟨x, hx⟩))
  · rw [e (0, x) ⟨i0, hx⟩]; exact congrArg Subtype.val (M2 ⟨x, hx⟩)

/-- the part of the plane over the collar, and its outer boundary -/
def As (G : ℂ → ℂ) (F N : Set ℂ) : Set ℂ := G ⁻¹' (N \ interior F)
/-- The preimage of points of the neighborhood outside the interior of the compact set with radius
one. -/
def Cs (G : ℂ → ℂ) (F N : Set ℂ) (r : ℂ → ℝ) : Set ℂ := {z | G z ∈ N \ interior F ∧ r (G z) = 1}

variable (X : Collar F N e θ r)
include X

lemma Collar.e_int {c : C} {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) : e (c, ρ) ∈ (interior F)ᶜ :=
  by
  have h1 : ContinuousOn (fun ρ => e (c, ρ)) (closure (Ioo 0 1)) := by
    rw [closure_Ioo zero_ne_one];
    exact X.e_cont.comp (by fun_prop) fun ρ hρ => ⟨trivial, hρ⟩
  have h2 : MapsTo (fun ρ => e (c, ρ)) (Ioo 0 1) (interior F)ᶜ := fun ρ hρ h =>
    (X.e_pos c ρ ⟨hρ.1, hρ.2.le⟩).2 (interior_subset h)
  have h3 := h2.closure_of_continuousOn h1
  rw [closure_Ioo zero_ne_one, isOpen_interior.isClosed_compl.closure_eq] at h3
  exact h3 hρ

lemma Collar.max_r {x : ℂ} (hx : x ∈ As G F N) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    max s (r (G x)) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_of_le_left hs.1, max_le hs.2 (X.r_mem hx).2⟩

/-- the radial paths outwards -/
lemma Collar.lift_out (hG : IsCoveringMapOn G (interior F)ᶜ) (hc : Continuous G) :
    ∃ Λ : ℝ × ℂ → ℂ,
      ContinuousOn Λ (Icc 0 1 ×ˢ As G F N) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ As G F N, G (Λ (s, x)) = e (θ (G x), max s (r (G x)))) ∧
          ∀ x ∈ As G F N, Λ (r (G x), x) = x :=
  by
  have tc : ContinuousOn (fun q : ℝ × ℂ => θ (G q.2)) (Icc 0 1 ×ˢ As G F N) :=
    X.θ_cont.comp (hc.comp continuous_snd).continuousOn fun q hq => hq.2
  have rc : ContinuousOn (fun q : ℝ × ℂ => r (G q.2)) (Icc 0 1 ×ˢ As G F N) :=
    X.r_cont.comp (hc.comp continuous_snd).continuousOn fun q hq => hq.2
  obtain ⟨Λ, a1, a2, a3⟩ :=
    lift_par (A := As G F N) hG (H := fun q => e (θ (G q.2), max q.1 (r (G q.2))))
      (X.e_cont.comp (tc.prodMk (continuousOn_fst.sup rc)) fun q hq =>
        ⟨trivial, X.max_r hq.2 hq.1⟩)
      (fun s hs x hx => X.e_int (X.max_r hx hs)) fun x hx => by
      dsimp only
      rw [max_eq_right (X.r_mem hx).1, X.right _ hx]
  refine ⟨Λ, a1, a2, fun x hx => ?_⟩
  have hr := X.r_mem hx
  have hs : Icc 0 (r (G x)) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hr.2
  refine
    Surf.lift_unique hG isPreconnected_Icc (g₁ := fun s => Λ (s, x)) (g₂ := fun _ => x)
      (a1.comp (by fun_prop) fun s hs' => ⟨hs hs', hx⟩) continuousOn_const (fun s hs' => ?_)
      (fun s hs' => ?_) (show (0 : ℝ) ∈ Icc 0 (r (G x)) from ⟨le_rfl, hr.1⟩) (a3 x hx)
      (show r (G x) ∈ Icc 0 (r (G x)) from ⟨hr.1, le_rfl⟩)
  · rw [a2 s (hs hs') x hx, max_eq_right hs'.2, X.right _ hx]
  · rw [a2 s (hs hs') x hx]; exact X.e_int (X.max_r hx (hs hs'))

/-- the radial paths inwards -/
lemma Collar.lift_in (hG : IsCoveringMapOn G (interior F)ᶜ) (hc : Continuous G) :
    ∃ E : ℂ × ℝ → ℂ,
      ContinuousOn E (Cs G F N r ×ˢ Icc 0 1) ∧
        (∀ c ∈ Cs G F N r, ∀ ρ ∈ Icc (0 : ℝ) 1, G (E (c, ρ)) = e (θ (G c), ρ)) ∧
          ∀ c ∈ Cs G F N r, E (c, 1) = c :=
  by
  have m1 : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have tc : ContinuousOn (fun q : ℝ × ℂ => θ (G q.2)) (Icc 0 1 ×ˢ Cs G F N r) :=
    X.θ_cont.comp (hc.comp continuous_snd).continuousOn fun q hq => hq.2.1
  obtain ⟨M, b1, b2, b3⟩ :=
    lift_par (A := Cs G F N r) hG (H := fun q => e (θ (G q.2), 1 - q.1))
      (X.e_cont.comp (tc.prodMk (by fun_prop)) fun q hq => ⟨trivial, m1 _ hq.1⟩)
      (fun s hs x _ => X.e_int (m1 s hs)) fun x hx =>
      by
      have := X.right _ hx.1
      rw [hx.2] at this; dsimp only; rw [sub_zero, this]
  refine
    ⟨fun q => M (1 - q.2, q.1), b1.comp (by fun_prop) fun q hq => ⟨m1 _ hq.2, hq.1⟩,
      fun c hc ρ hρ => ?_, fun c hc => ?_⟩
  · have := b2 (1 - ρ) (m1 ρ hρ) c hc; dsimp only at this; rwa [sub_sub_cancel] at this
  · dsimp only; rw [sub_self]; exact b3 c hc

lemma Collar.lifts_agree (hG : IsCoveringMapOn G (interior F)ᶜ) {c : C} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g₁ g₂ : ℝ → ℂ} (h₁ : ContinuousOn g₁ (Icc 0 1)) (h₂ : ContinuousOn g₂ (Icc 0 1))
    (e₁ : ∀ s ∈ Icc (0 : ℝ) 1, G (g₁ s) = e (c, s))
    (e₂ : ∀ s ∈ Icc (0 : ℝ) 1, G (g₂ s) = e (c, max s ρ)) (u : ℝ) (hu : u ∈ Icc ρ 1)
    (h : g₁ u = g₂ u) (v : ℝ) (hv : v ∈ Icc ρ 1) : g₁ v = g₂ v :=
  by
  have hs : Icc ρ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hρ
  have h3 : EqOn g₁ g₂ (Icc ρ 1) :=
    Surf.lift_unique hG isPreconnected_Icc (h₁.mono hs) (h₂.mono hs)
      (fun s hs' => by rw [e₁ s (hs hs'), e₂ s (hs hs'), max_eq_left hs'.1])
      (fun s hs' => by rw [e₁ s (hs hs')]; exact X.e_int (hs hs')) hu h
  exact h3 hv

/-- they are the same paths -/
lemma Collar.lift_data (hG : IsCoveringMapOn G (interior F)ᶜ) (hc : Continuous G) :
    ∃ (o : ℂ → ℂ) (E : ℂ × ℝ → ℂ),
      ContinuousOn o (As G F N) ∧
        MapsTo o (As G F N) (Cs G F N r) ∧
          ContinuousOn E (Cs G F N r ×ˢ Icc 0 1) ∧
            (∀ c ∈ Cs G F N r, ∀ ρ ∈ Icc (0 : ℝ) 1, G (E (c, ρ)) = e (θ (G c), ρ)) ∧
              (∀ x ∈ As G F N, E (o x, r (G x)) = x) ∧
                ∀ c ∈ Cs G F N r, ∀ ρ ∈ Icc (0 : ℝ) 1, o (E (c, ρ)) = c :=
  by
  obtain ⟨Λ, a1, a2, a3⟩ := X.lift_out hG hc
  obtain ⟨E, b1, b2, b3⟩ := X.lift_in hG hc
  have a4 : ∀ x ∈ As G F N, G (Λ (1, x)) = e (θ (G x), 1) := fun x hx => by
    rw [a2 1 i1 x hx, max_eq_left (X.r_mem hx).2]
  have a5 : ∀ x ∈ As G F N, Λ (1, x) ∈ Cs G F N r := fun x hx => by
    rw [Cs, mem_ofPred_eq, a4 x hx];
    exact ⟨sub_int (X.e_pos _ 1 ⟨one_pos, le_rfl⟩), (X.left _ 1 i1).2⟩
  have key :
    ∀ c ∈ Cs G F N r,
      ∀ x ∈ As G F N,
        θ (G x) = θ (G c) →
          ∀ u ∈ Icc (r (G x)) 1,
            E (c, u) = Λ (u, x) → ∀ v ∈ Icc (r (G x)) 1, E (c, v) = Λ (v, x) :=
    fun c hc x hx h2 =>
    X.lifts_agree hG (X.r_mem hx).1 (b1.comp (by fun_prop) fun s hs' => ⟨hc, hs'⟩)
      (a1.comp (by fun_prop) fun s hs' => ⟨hs', hx⟩) (b2 c hc) fun s hs =>
      (a2 s hs x hx).trans (by rw [h2])
  refine
    ⟨fun x => Λ (1, x), E, a1.comp (by fun_prop) fun x hx => ⟨i1, hx⟩, a5, b1, b2,
      fun x hx => ?_, fun c hc' ρ hρ => ?_⟩
  · have hr := X.r_mem hx
    have h1 : θ (G x) = θ (G (Λ (1, x))) := by rw [a4 x hx]; exact (X.left _ 1 i1).1.symm
    exact
      (key _ (a5 x hx) x hx h1 1 ⟨hr.2, le_rfl⟩ (b3 _ (a5 x hx)) _ ⟨le_rfl, hr.2⟩).trans
        (a3 x hx)
  · have hg := b2 c hc' ρ hρ
    have hl := X.left (θ (G c)) ρ hρ
    have hr : r (G (E (c, ρ))) = ρ := by rw [hg]; exact hl.2
    have hx' : E (c, ρ) ∈ As G F N :=
      by
      rw [As, mem_preimage, hg]
      refine ⟨?_, X.e_int hρ⟩
      rcases hρ.1.eq_or_lt with h | h
      · rw [← h]; exact X.front ⟨X.e_zero _, X.e_int i0⟩
      · exact (X.e_pos _ ρ ⟨h, hρ.2⟩).1
    have h1 := a3 _ hx'
    rw [hr] at h1
    exact
      ((key c hc' _ hx' (by rw [hg]; exact hl.1) ρ ⟨hr.le, hρ.2⟩ h1.symm 1
            ⟨(X.r_mem hx').2, le_rfl⟩).symm.trans
        (b3 c hc'))

/--
**Collars lift to covering surfaces.** `G` is a covering over the complement of the interior of `F`.
-/
theorem Collar.lift (hG : IsCoveringMapOn G (interior F)ᶜ) (hc : Continuous G)
    (hcl : IsClosedMap G) (hne : Function.Surjective G) :
    ∃ (C' : Type) (_ : TopologicalSpace C') (e' : C' × ℝ → ℂ) (θ' : ℂ → C') (r' : ℂ → ℝ),
      Collar (G ⁻¹' F) (G ⁻¹' N) e' θ' r' :=
  by
  classical
  obtain ⟨o, E, o1, o2, b1, b2, b3, b4⟩ := X.lift_data hG hc
  have hc₀ : ∃ z, z ∈ Cs G F N r :=
    by
    obtain ⟨z₀, hz₀⟩ := hne (e (θ 0, 1))
    exact ⟨z₀, by
      rw [Cs, mem_ofPred_eq, hz₀]
      exact ⟨sub_int (X.e_pos _ 1 ⟨one_pos, le_rfl⟩), (X.left _ 1 i1).2⟩⟩
  obtain ⟨c₀, hc₀⟩ := hc₀
  let θ' : ℂ → Cs G F N r := fun x => if h : x ∈ As G F N then ⟨o x, o2 h⟩ else ⟨c₀, hc₀⟩
  have ht : ∀ x (h : x ∈ As G F N), θ' x = ⟨o x, o2 h⟩ := fun x h => dite_eq_left h
  have hi : ∀ {x}, x ∉ interior (G ⁻¹' F) → G x ∉ interior F := fun hx h =>
    hx
      (mem_interior.2
        ⟨G ⁻¹' interior F, preimage_mono interior_subset, isOpen_interior.preimage hc, h⟩)
  have mN : ∀ {x}, x ∈ G ⁻¹' N \ interior (G ⁻¹' F) → x ∈ As G F N := fun hx =>
    ⟨hx.1, hi hx.2⟩
  have r1 : ContinuousOn (fun q : Cs G F N r × ℝ => E (q.1.val, q.2)) (univ ×ˢ Icc 0 1) :=
    b1.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => ⟨q.1.property, hq.2⟩
  have r2 : ContinuousOn (fun x => r (G x)) (G ⁻¹' N \ interior (G ⁻¹' F)) :=
    X.r_cont.comp hc.continuousOn fun x hx => mN hx
  suffices h :
    Collar (G ⁻¹' F) (G ⁻¹' N) (fun q : Cs G F N r × ℝ => E (q.1.val, q.2)) θ'
      (fun x => r (G x))
    from ⟨_, _, _, _, _, h⟩
  refine
    { e_cont := r1, e_zero := fun c => ?_, e_pos := fun c ρ hρ => ?_,
      e_small := fun O hO hF => ?_, θ_cont := ?_, r_cont := r2,
      r_zero := fun x hx => X.r_zero (G x) ⟨hx.1, hi hx.2⟩,
      r_pos := fun x hx => X.r_pos (G x) hx, right := fun x hx => ?_,
      left := fun c ρ hρ => ?_, front := fun x hx => X.front ⟨hx.1, hi hx.2⟩,
      nhd := fun δ hδ => ?_ }
  · rw [mem_preimage, b2 c.val c.property 0 i0]; exact X.e_zero _
  · have := X.e_pos (θ (G c.val)) ρ hρ
    rw [← b2 c.val c.property ρ (Ioc_subset_Icc_self hρ)] at this; exact this
  · obtain ⟨W, w1, w2, w3⟩ : ∃ W, IsOpen W ∧ F ⊆ W ∧ G ⁻¹' W ⊆ O :=
      ⟨(G '' Oᶜ)ᶜ, (hcl _ hO.isClosed_compl).isOpen_compl, fun w hw => by
        rintro ⟨z, hz, rfl⟩; exact hz (hF hw), fun z hz => by
        by_contra h
        exact hz ⟨z, h, rfl⟩⟩
    obtain ⟨δ, d1, d2⟩ := X.e_small W w1 w2
    exact
      ⟨δ, d1, fun c ρ hρ hd =>
        w3
          (by rw [mem_preimage,
                b2 c.val c.property ρ (Ioc_subset_Icc_self hρ)]; exact d2 _ ρ hρ hd)⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 :
      Continuous fun x : (G ⁻¹' N \ interior (G ⁻¹' F) : Set ℂ) =>
        (⟨o x.val, o2 (mN x.property)⟩ : Cs G F N r) :=
      Continuous.subtype_mk (o1.comp_continuous continuous_subtypeVal fun x => mN x.property) _
    exact h1.congr fun x => (ht _ (mN x.property)).symm
  · rw [ht x (mN hx)]; exact b3 x (mN hx)
  · have hg := b2 c.val c.property ρ hρ
    have hl := X.left (θ (G c.val)) ρ hρ
    refine ⟨?_, by rw [hg]; exact hl.2⟩
    have hx' : E (c.val, ρ) ∈ As G F N :=
      by
      rw [As, mem_preimage, hg]
      refine ⟨?_, X.e_int hρ⟩
      rcases hρ.1.eq_or_lt with h | h
      · rw [← h]; exact X.front ⟨X.e_zero _, X.e_int i0⟩
      · exact (X.e_pos _ ρ ⟨h, hρ.2⟩).1
    rw [ht _ hx']; exact Subtype.ext (b4 c.val c.property ρ hρ)
  · obtain ⟨O, o1, o2, o3⟩ := X.nhd δ hδ
    exact ⟨G ⁻¹' O, o1.preimage hc, preimage_mono o2, fun x hx => o3 _ hx⟩

end Lift

lemma surj_iter (a : ℂ) (t : ℕ) : Function.Surjective (f a)^[t] := by
  refine Function.Surjective.iterate (fun w => ?_) t
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w - a) (n := 2) two_pos
  exact ⟨z, by simp only [f]; rw [hz]; ring⟩

/-- **A collar at every time `t`.** -/
theorem collar_t (hS : Annul.Schoenflies) (hBJ : BasinJordan) {a : ℂ} {p : ℕ} [NeZero p]
    (Mo : Height.Model a p) (t : ℕ) :
    ∃ (C : Type) (_ : TopologicalSpace C) (N : Set ℂ) (e : C × ℝ → ℂ) (θ : ℂ → C) (r :
      ℂ → ℝ), Collar (DT a p t) N e θ r :=
  by
  obtain ⟨g, Δ⟩ := exists_disks hS hBJ Mo
  obtain ⟨C, tC, N, e, θ, r, X⟩ := Δ.collar
  have h1 : IsCoveringMapOn (f a)^[t] (interior (⋃ i, DD a p i))ᶜ :=
    ((double_f a).cov_iter t).mono
      (compl_subset_compl.2
        (by
          rintro _ ⟨k, -, rfl⟩
          have := cv_interior Mo (k + 1)
          rwa [Function.iterate_succ_apply] at this))
  obtain ⟨C', tC', e', θ', r', X'⟩ :=
    X.lift h1 ((Prim.f_cont a).iterate t) (isClosedMap_of_dbl (double_f a) t)
      (surj_iter a t)
  exact ⟨C', tC', _, e', θ', r', X'⟩

/-- `K_i` goes to `D_i` under the marking of Theorem 2.5. The paper does not say this. -/
theorem Mk.start_base {a : ℂ} {p : ℕ} [NeZero p] {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ}
    {L : ZMod p → Set ℂ} {N : ℕ} {h k : ℂ → ℂ} {hh kk : ℕ → ℕ → ℂ → ℂ}
    {T : ℕ → ℕ → ℝ × ℂ → ℂ} (M : Mk a p F U L N h k hh kk T) {V W : ZMod p → Set ℂ}
    {φ Θ φ' Θ' : ZMod p → ℂ → ℂ} (S : Sides a p F x₀ U L N V W φ Θ φ' Θ') {γ : ℝ → ℂ}
    (hγ : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ ⋃ i, L i) {x : C(I, ℂ)} (hx : Rd k (DT a p 0) γ x)
    {i : ZMod p} (hb : Beg γ (L i)) : x 0 ∈ DD a p i :=
  by
  have hE := Mk.isoD S 0 i
  obtain ⟨O, o1, o2, o3, o4⟩ := S.s₁.iso' (S.WU 0 (Nat.zero_le _)) i
  have h1 : EndTo k (L i) (DD a p i) :=
    label_dn (D := DT a p 0) M.base (S.s₀.A i) (S.s₁.A i) hE ⟨O, o1, o2, o3, o4⟩
      (subset_iUnion L i) (M.lab i)
  refine beg_land hE hx.proper.1 (hx.hom.beg hE fun Q hQ hF => ?_)
  obtain ⟨Q', q1, q2, q3⟩ := h1 Q hQ hF
  obtain ⟨δ, d1, d2⟩ := hb Q' q1 q2
  exact ⟨δ, d1, fun u hu hd => q3 _ ⟨d2 u hu hd, fun h => hγ u hu (mem_iUnion.2 ⟨i, h⟩)⟩⟩

/-! ### Trivial paths -/

/-- `γ` can be homotoped, as a proper path of `U \ 𝒦`, into every neighborhood of `𝒦` -/
def OTriv (U 𝒦 : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ∀ O, IsOpen O → 𝒦 ⊆ O → ∃ δ, OHomV U 𝒦 γ δ ∧ ∀ u ∈ Ioo (0 : ℝ) 1, δ u ∈ O

section Sph
variable (hS : Annul.Schoenflies) (hBJ : BasinJordan) {a : ℂ} {p : ℕ} [NeZero p]
  (φ : Set ℂ → ℂ → ℂ) (Mo : Height.Model a p)

lemma proper_inc {t : ℕ} {x : C(I, ℂ)} (h : Proper (DT a p t) x) :
    Proper ((sys hS hBJ a p φ Mo).Fl t) (inc.comp x) := by
  rw [← pre_Fl hS hBJ a p φ Mo t] at h; exact h

lemma hom_inc {t : ℕ} {x y : C(I, ℂ)} (h : Hom (DT a p t) x y) :
    Hom ((sys hS hBJ a p φ Mo).Fl t) (inc.comp x) (inc.comp y) := by
  rw [← pre_Fl hS hBJ a p φ Mo t] at h; exact AmpFinal.Hom.map inc h

/-- a path that is not trivial in the surface is not trivial in the model -/
theorem not_trivial {h k : ℂ → ℂ} {𝒦 U : Set ℂ} {t : ℕ} (X : Ident h k (DT a p t) 𝒦 U) {γ : ℝ → ℂ}
    (hγ : OPath 𝒦 γ) (hU : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ U) (hn : ¬ OTriv U 𝒦 γ) {x : C(I, ℂ)}
    (hx : Rd k (DT a p t) γ x) : ¬ Trivial ((sys hS hBJ a p φ Mo).Fl t) (inc.comp x) := fun ⟨H,
        h0, h1, h2⟩ => hn fun O hO hF => by
  obtain ⟨O', o1, o2, o3⟩ := X.up O hO hF
  set M := sys hS hBJ a p φ Mo
  have hD : IsClosed (M.Dl t) := (isClosed_iUnion_of_finite M.D_closed).preimage
      (M.f.continuous.iterate t)
  have hOut : IsClosed M.Out := M.Out_closed
  have hdis := M.Dl_Out t
  have coe_in : ∀ {z : ℂ} {Q : Set ℂ}, (z : Sph) ∈ ((↑) '' Q : Set Sph) ↔ z ∈ Q := fun {z Q}
      => OnePoint.coe_injective.mem_set_image
  have D_in : ∀ {Q : Set ℂ}, DT a p t ⊆ Q → M.Dl t ⊆ ((↑) '' Q : Set Sph) := fun {Q} hQ y hy => by
    induction y using OnePoint.rec with
    | infty => exact (disjoint_left.1 hdis hy rfl).elim
    | coe z => exact coe_in.2 (hQ ((coe_Dl hS hBJ a p φ Mo t z).1 hy))
  have op_in : ∀ {Q : Set ℂ}, IsOpen Q → IsOpen ((↑) '' Q : Set Sph) := fun hQ =>
      OnePoint.isOpenEmbedding_coe.isOpenMap _ hQ
  -- the ends stay at the disks
  have hF' : ∀ s u, (u = 0 ∨ u = 1) → H (s, u) ∈ M.Fl t := fun s u hu => by
    by_cases hs : s = 1
    · rw [hs]; exact h2 u
    · rcases hu with rfl | rfl
      exacts [(h1 s hs).1, (h1 s hs).2.1]
  have h00 : ∀ u, (u = 0 ∨ u = 1) → H (0, u) ∈ M.Dl t := fun u hu => by
    rw [h0]; refine (coe_Dl hS hBJ a p φ Mo t _).2 ?_
    rcases hu with rfl | rfl
    exacts [hx.proper.1, hx.proper.2.1]
  have hE : ∀ s u, (u = 0 ∨ u = 1) → H (s, u) ∈ M.Dl t := fun s u hu =>
    AmpFinal.stay hD hOut hdis (isPreconnected_range (H.continuous.comp (by fun_prop : Continuous
        fun s : I => (s, u)))) (by rintro _ ⟨s, rfl⟩; exact hF' s u hu) ⟨_, ⟨0, rfl⟩, h00 u hu⟩
        ⟨s, rfl⟩
  have hL : ∀ u, H (1, u) ∈ M.Dl t := fun u =>
    AmpFinal.stay hD hOut hdis (isPreconnected_range (H.continuous.comp (by fun_prop : Continuous
        fun u : I => ((1 : I), u)))) (by rintro _ ⟨u, rfl⟩; exact h2 u) ⟨_, ⟨0, rfl⟩,
        hE 1 0 (Or.inl rfl)⟩ ⟨u, rfl⟩
  -- a path of the homotopy that runs in `O'`
  obtain ⟨A, B, a1, -, a3, a4, a5⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : I)))
      (isCompact_univ (X := I)) ((op_in o1).preimage H.continuous) (by
    rintro ⟨s, u⟩ ⟨rfl, -⟩; exact D_in o2 (hL u))
  obtain ⟨s₀, b1, b2⟩ : ∃ s₀ : I, s₀ ∈ A ∧ s₀ ≠ 1 := by
    have h3 : A ∈ 𝓝 (1 : I) := a1.mem_nhds (a3 rfl)
    have h4 : (𝓝[≠] (1 : I)).NeBot := inferInstance
    obtain ⟨s, h5, h6⟩ := (h4.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds h3)
        self_mem_nhdsWithin))
    exact ⟨s, h5, h6⟩
  let pr : ℝ → I := projIcc 0 1 zero_le_one
  have prc : Continuous pr := continuous_projIcc
  let J : ℝ × ℝ → Sph := fun q => H (pr q.1 * s₀, pr q.2)
  have Jc : Continuous J := H.continuous.comp (by fun_prop)
  have pi : ∀ u ∈ Ioo (0 : ℝ) 1, pr u ≠ 0 ∧ pr u ≠ 1 := fun u hu => by
    have : (pr u : ℝ) = u := by simp only [pr]; rw [projIcc_of_mem _ (Ioo_subset_Icc_self hu)]
    exact ⟨fun h => hu.1.ne' (by rw [← this, h]; rfl), fun h => hu.2.ne (by rw [← this, h]; rfl)⟩
  have ns : ∀ s : I, s * s₀ ≠ 1 := fun s h => b2 (le_antisymm s₀.property.2 (by
    have h3 : (s : ℝ) * s₀ = 1 := congrArg Subtype.val h
    change (1 : ℝ) ≤ s₀
    nlinarith [s.property.2, s₀.property.1, s.property.1]))
  have Jn : ∀ s, ∀ u ∈ Ioo (0 : ℝ) 1, J (s, u) ∉ M.Fl t := fun s u hu => (h1 _ (ns _)).2.2 _ (pi u
      hu).1 (pi u hu).2
  have Ji : ∀ s, ∀ u ∈ Ioo (0 : ℝ) 1, J (s, u) ≠ OnePoint.infty := fun s u hu h => Jn s u hu (h ▸
      infty_Fl hS hBJ a p φ Mo t)
  have JL : LHtp (M.Dl t) J := ⟨Jc.continuousOn, fun s _ u hu h => Jn s u hu (Or.inl h),
      fun s _ => hE _ _ (Or.inl (projIcc_left _)), fun s _ => hE _ _ (Or.inr (projIcc_right _))⟩
  have JO := JL.toOHtp
  have dn_in : ∀ {y : Sph} {Q : Set ℂ}, y ∈ ((↑) '' Q : Set Sph) → dn y ∈ Q := fun {y Q}
      h => by obtain ⟨z, hz, rfl⟩ := h; exact hz
  have K : OHom (DT a p t) (op x) fun u => dn (J (1, u)) := by
    refine ⟨fun q => dn (J q), ⟨dn_cont.comp Jc.continuousOn fun q hq => Ji q.1 q.2 hq.2,
        fun s hs u hu h => Jn s u hu ?_, fun Q hQ hF => ?_, fun Q hQ hF => ?_⟩, fun u hu => ?_,
        fun _ _ => rfl⟩
    · rw [← coe_dn (Ji s u hu)]; exact (coe_Fl hS hBJ a p φ Mo t _).2 h
    · obtain ⟨δ, d1, d2⟩ := JO.src _ (op_in hQ) (D_in hF); exact ⟨δ, d1, fun s hs u hu hd => dn_in
        (d2 s hs u hu hd)⟩
    · obtain ⟨δ, d1, d2⟩ := JO.tgt _ (op_in hQ) (D_in hF); exact ⟨δ, d1, fun s hs u hu hd => dn_in
        (d2 s hs u hu hd)⟩
    · have : J (0, u) = (op x u : ℂ) := by simp only [J, pr]; rw [projIcc_left]; exact (congrArg
        (fun s => H (s, _)) (zero_mul s₀)).trans (h0 _)
      dsimp only; rw [this]; rfl
  have e1 := (X.up_ohom (hx.hom.trans K)).congr (fun u hu => X.hk _ ⟨hU u hu, hγ.avoid u hu⟩)
      fun _ _ => rfl
  refine ⟨_, e1, fun u hu => o3 _ ⟨dn_in (a5 (mk_mem_prod ?_ (a4 trivial))), K.right.avoid u hu⟩⟩
  have : pr 1 = 1 := projIcc_right _
  dsimp only; rw [this, one_mul]; exact b1

/--
**From a path of the surface to an arc of the model**, at every time `t`: an embedded path of `U \
𝒦` (`𝒦 = F^{-t}(…)`) between components of `𝒦` that is not trivial is read as a horizontal arc
of `ℂ \ P^{-t}(D)`. -/
theorem harc {h k : ℂ → ℂ} {𝒦 U : Set ℂ} {t : ℕ} (X : Ident h k (DT a p t) 𝒦 U) {γ : ℝ → ℂ}
    (hγ : OPath 𝒦 γ) (hU : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ U) (hi : InjOn γ (Ioo 0 1))
    (hn : ¬OTriv U 𝒦 γ) {x : C(I, ℂ)} (hx : Rd k (DT a p t) γ x) :
    (sys hS hBJ a p φ Mo).HArc t (inc.comp x) :=
  by
  refine
    ⟨proper_inc hS hBJ φ Mo hx.proper, (coe_Dl hS hBJ a p φ Mo t _).2 hx.proper.1,
      (coe_Dl hS hBJ a p φ Mo t _).2 hx.proper.2.1, not_trivial hS hBJ φ Mo X hγ hU hn hx,
      ?_⟩
  obtain ⟨C, tC, N, e, θ, r, Y⟩ := collar_t hS hBJ Mo t
  have hk := X.dn_path hγ hU
  obtain ⟨ε₀, e1, e2⟩ := Y.land_good hk
  obtain ⟨y, y1, y2, t₀, t₁, y3⟩ :=
    e2 (min ε₀ 1 / 2) ⟨by positivity, by linarith [min_le_left ε₀ 1]⟩
  have hki : InjOn (fun u => k (γ u)) (Ioo 0 1) := fun u hu v hv h1 => hi hu hv (by
    rw [← X.hk _ ⟨hU u hu, hγ.avoid u hu⟩, ← X.hk _ ⟨hU v hv, hγ.avoid v hv⟩];
        exact congrArg h h1)
  have hj := y3.inj Y hk (by positivity) (by linarith [min_le_right ε₀ 1]) hki
  have hC := cyc_model Mo fun i hi => (hBJ a p (NeZero.pos p) Mo i hi).1
  exact
    ⟨inc.comp y,
      hom_inc hS hBJ φ Mo
        ((lands hS hBJ Mo hC t).uniq _ _ hx.proper y1 (hx.hom.symm.trans y2)),
      OnePoint.coe_injective.comp hj⟩

/--
**Finitely many disjoint embedded paths have disjoint embedded representatives**, at every time `t`
-/
theorem real {ι : Type} [Finite ι] {h k : ℂ → ℂ} {𝒦 U : Set ℂ} {t : ℕ}
    (X : Ident h k (DT a p t) 𝒦 U) {γ : ι → ℝ → ℂ} (hγ : ∀ i, OPath 𝒦 (γ i))
    (hU : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, γ i u ∈ U) (hi : ∀ i, InjOn (γ i) (Ioo 0 1))
    (hd : ∀ i j, i ≠ j → ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, γ i u ≠ γ j v)
    {x : ι → C(I, ℂ)} (hx : ∀ i, Rd k (DT a p t) (γ i) (x i)) :
    ∃ y : ι → C(I, Sph),
      (∀ i,
          Hom ((sys hS hBJ a p φ Mo).Fl t) (inc.comp (x i)) (y i) ∧
            Function.Injective (y i)) ∧
        ∀ i j, i ≠ j → Disjoint (range (y i)) (range (y j)) :=
  by
  obtain ⟨C, tC, N, e, θ, r, Y⟩ := collar_t hS hBJ Mo t
  have hk := fun i => X.dn_path (hγ i) (hU i)
  choose ε₀ e1 e2 using fun i =>
    Y.land_good
      (hk i)
        -- one height for all paths
  obtain ⟨ε, h0, h1, h2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i, ε < ε₀ i :=
    by
    have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 ∧ ∀ i, ε < ε₀ i :=
      by
      refine
        (eventually_mem_nhdsWithin).and
          (((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds).and ?_)
      exact
        eventually_all.2 fun i => (eventually_lt_nhds (e1 i)).filter_mono nhdsWithin_le_nhds
    exact h3.exists
  choose y y1 y2 t₀ t₁ y3 using fun i => e2 i ε ⟨h0, h2 i⟩
  have hkk :
    ∀ i j,
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, k (γ i u) = k (γ j v) → γ i u = γ j v :=
    fun i j u hu v hv h1 => by
    rw [← X.hk _ ⟨hU i u hu, (hγ i).avoid u hu⟩, ← X.hk _ ⟨hU j v hv, (hγ j).avoid v hv⟩];
    exact congrArg h h1
  have L := lands hS hBJ Mo (cyc_model Mo fun i hi => (hBJ a p (NeZero.pos p) Mo i hi).1) t
  refine
    ⟨fun i => inc.comp (y i), fun i =>
      ⟨hom_inc hS hBJ φ Mo (L.uniq _ _ (hx i).proper (y1 i) ((hx i).hom.symm.trans (y2 i))),
        OnePoint.coe_injective.comp
          ((y3 i).inj Y (hk i) h0 h1 fun u hu v hv h3 =>
            hi i hu hv (hkk i i u hu v hv h3))⟩,
      fun i j hij => ?_⟩
  have hdd :=
    (y3 i).disj Y (hk i) (hk j) h0 h1 (y3 j) fun u hu v hv h3 =>
      hd i j hij u hu v hv (hkk i j u hu v hv h3)
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  exact disjoint_left.1 hdd ⟨u, rfl⟩ ⟨v, OnePoint.coe_injective hv⟩

/-! ### The canonical arcs -/

section Marks
variable {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {L : ZMod p → Set ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ}
  (D : Surf.Canon U L lw Cerr)

/-- the middle leaf of a horizontal canonical rectangle -/
def leaf (i : Fin D.m) (y : ℝ) : ℂ := D.qh i ((D.XH i / 2 : ℝ) + y * Complex.I)

/--
**PROVED where used** (`CanonProof.Listed.essential`; the definition of the canonical weighted arc
diagram, [Kah06, 2.2 and 2.3]): its arcs have positive weight, and are not trivial. `Surf.Canon`
does not record this.
-/
def Essential : Prop :=
  ∀ i, 0 < D.XH i ∧ ¬OTriv U (⋃ i, L i) (leaf D i)

variable {D} (hD : Essential D)
include hD

lemma leaf_mem (i : Fin D.m) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ((D.XH i / 2 : ℝ) + y * Complex.I : ℂ) ∈ Surf.Bx (D.XH i) :=
  by
  have h := (hD i).1
  refine ⟨?_, ?_⟩
  · simp only [mem_preimage, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    constructor <;> linarith
  · simpa using hy

lemma leaf_maps (i : Fin D.m) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    leaf D i y ∈ U \ ⋃ i, L i :=
  D.rh.maps i (leaf_mem hD i hy)

lemma leaf_beg (i : Fin D.m) : Beg (leaf D i) (L (D.hs i)) := fun O hO hF => by
  have h := D.h_start i (D.XH i / 2) ⟨by linarith [(hD i).1], by linarith [(hD i).1]⟩ O hO hF
  obtain ⟨u, u1, u2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨u, u1, fun t ht hd => u2 ⟨ht.1, hd⟩⟩

lemma leaf_end (i : Fin D.m) : Beg (flip (leaf D i)) (L (D.ht i)) := fun O hO hF => by
  have h := D.h_end i (D.XH i / 2) ⟨by linarith [(hD i).1], by linarith [(hD i).1]⟩ O hO hF
  obtain ⟨u, u1, u2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
  exact ⟨1 - u, sub_pos.2 u1, fun t ht hd => u2 ⟨by linarith, by linarith [ht.1]⟩⟩

lemma leaf_path (i : Fin D.m) : OPath (⋃ i, L i) (leaf D i) :=
  OPath.of_beg ((D.rh.hol i).continuousOn.comp (by fun_prop) fun _ hy => leaf_mem hD i hy)
    (fun _ hy => (leaf_maps hD i hy).2) ((leaf_beg hD i).mono (subset_iUnion L _))
    ((leaf_end hD i).mono (subset_iUnion L _))

lemma leaf_inj (i : Fin D.m) : InjOn (leaf D i) (Ioo 0 1) := fun y hy z hz h => by
  have := D.rh.inj i (leaf_mem hD i hy) (leaf_mem hD i hz) h
  simpa using congrArg Complex.im this

lemma leaf_disj {i j : Fin D.m} (h : i ≠ j) :
    ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, leaf D i u ≠ leaf D j v := fun _ hu _ hv e =>
  disjoint_left.1 (D.rh.disj i j h) ⟨_, leaf_mem hD i hu, rfl⟩ ⟨_, leaf_mem hD j hv, e.symm⟩

/-- the marking of the arcs, from representatives in `ℂ \ D` -/
def mk (x : Fin D.m → C(I, ℂ)) (α : Fin D.m × Bool) : C(I, Sph) :=
  if α.2 then inc.comp (x α.1) else revp (inc.comp (x α.1))

omit hD in
/--
The fields `rev_ne`, `mark_arc`, `mark_src`, `mark_rev`, `mark_disj` of `AmpFinal.Align` for `mark
= mk x` and the arcs `Fin D.m × Bool` of `Surf.Canon.arcs`, with `rev α = (α.1, !α.2)` and
`asrc α = if α.2 then D.hs α.1 else D.ht α.1`. By `read`, `x i` represents the middle leaf of the
`i`-th rectangle under the marking `h = k⁻¹` of Theorem 2.5.
-/
structure ArcMarks (D : Surf.Canon U L lw Cerr) (k : ℂ → ℂ) (x : Fin D.m → C(I, ℂ)) :
    Prop where
  read : ∀ i, Rd k (DT a p 0) (leaf D i) (x i)
  rev_ne : ∀ α : Fin D.m × Bool, (α.1, !α.2) ≠ α
  mark_arc : ∀ α, (sys hS hBJ a p φ Mo).HArc 0 (mk x α)
  mark_src : ∀ α, mk x α 0 ∈ (sys hS hBJ a p φ Mo).D (if α.2 then D.hs α.1 else D.ht α.1)
  mark_rev : ∀ α, Hom ((sys hS hBJ a p φ Mo).Fl 0) (mk x (α.1, !α.2)) (revp (mk x α))
  mark_disj :
    ∃ R : Fin D.m × Bool → C(I, Sph),
      (∀ α, Hom ((sys hS hBJ a p φ Mo).Fl 0) (mk x α) (R α) ∧ Function.Injective (R α)) ∧
        (∀ α, range (R (α.1, !α.2)) = range (R α)) ∧
          ∀ α α', α' ≠ α → α' ≠ (α.1, !α.2) → Disjoint (range (R α)) (range (R α'))

/-- **The marking of the canonical arcs**, from the marking of the planar pair. -/
theorem exists_mark {N : ℕ} {h k : ℂ → ℂ} {hh kk : ℕ → ℕ → ℂ → ℂ} {T : ℕ → ℕ → ℝ × ℂ → ℂ}
    (M : Mk a p F U L N h k hh kk T) {V W : ZMod p → Set ℂ} {φ₁ Θ φ' Θ' : ZMod p → ℂ → ℂ}
    (S : Sides a p F x₀ U L N V W φ₁ Θ φ' Θ') : ∃ x, ArcMarks hS hBJ φ Mo D k x :=
  by
  have hC := cyc_model Mo fun i hi => (hBJ a p (NeZero.pos p) Mo i hi).1
  have L0 := lands hS hBJ Mo hC 0
  have X : Ident h k (DT a p 0) (⋃ i, L i) U := M.base
  choose x hx using fun i =>
    Rd.exists_ X L0 (leaf_path hD i) fun u hu => (leaf_maps hD i hu).1
  have ha := fun i =>
    harc hS hBJ φ Mo X (leaf_path hD i) (fun u hu => (leaf_maps hD i hu).1) (leaf_inj hD i)
      (hD i).2 (hx i)
  have hs : ∀ i, x i 0 ∈ DD a p (D.hs i) := fun i =>
    M.start_base S (fun u hu => (leaf_maps hD i hu).2) (hx i) (leaf_beg hD i)
  have ht : ∀ i, x i 1 ∈ DD a p (D.ht i) := fun i =>
    by
    have :=
      M.start_base S (γ := flip (leaf D i)) (fun u hu => (leaf_maps hD i (io hu)).2)
        (hx i).rev (leaf_end hD i)
    simpa using this
  have mk1 : ∀ i, mk x (i, true) = inc.comp (x i) := fun _ => rfl
  have mk0 : ∀ i, mk x (i, false) = revp (inc.comp (x i)) := fun _ => rfl
  have hr : ∀ α : Fin D.m × Bool, Proper ((sys hS hBJ a p φ Mo).Fl 0) (mk x α) :=
    by
    rintro ⟨i, _ | _⟩
    exacts [(ha i).1.revp, (ha i).1]
  refine ⟨x, hx, fun α h => ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg Prod.snd h; simp at this
  · rintro ⟨i, _ | _⟩
    · exact (ha i).revp
    · exact ha i
  · rintro ⟨i, _ | _⟩
    · rw [mk0]; exact ⟨x i 1, ht i, by simp⟩
    · exact ⟨x i 0, hs i, rfl⟩
  · rintro ⟨i, _ | _⟩
    · have := AmpFinal.Hom.refl (hr (i, true))
      simpa [mk0, mk1] using this
    · exact AmpFinal.Hom.refl (hr (i, false))
  · obtain ⟨y, y1, y2⟩ :=
      real hS hBJ φ Mo X (leaf_path hD) (fun i u hu => (leaf_maps hD i hu).1) (leaf_inj hD)
        (fun i j hij => leaf_disj hD hij) hx
    have rg :
      ∀ (i : Fin D.m) (b : Bool),
        range (if b then y i else revp (y i) : C(I, Sph)) = range (y i) :=
      by
      rintro i (_ | _)
      · simp [AmpFinal.range_revp]
      · simp
    refine
      ⟨fun α => if α.2 then y α.1 else revp (y α.1), ?_, fun α =>
        (rg _ _).trans (rg _ _).symm, ?_⟩
    · rintro ⟨i, _ | _⟩
      · exact ⟨(y1 i).1.revp, (y1 i).2.comp unitInterval.symm_bijective.injective⟩
      · exact y1 i
    · rintro ⟨i, b⟩ ⟨j, c⟩ h1 h2
      have hij : i ≠ j := by
        rintro rfl
        cases b <;> cases c <;> simp at h1 h2
      dsimp only
      rw [rg, rg]; exact y2 i j hij

end Marks
end Sph

/-- **The model side of `AmpFinal.Align` for an actual map**: a planar pair with a primitive cycle
that is marked by `f_a` up to time `N ≥ 1` in the sense of [Jas26a, Theorem 2.5] has the
homeomorphisms `h_{n,t}` of Lemma 2.6 with everything in `Mk`, and its canonical arcs are marked
by arcs of the model `sys`.

`hS`: ACCEPTED (Schoenflies). `hBJ`: ACCEPTED, see `BasinJordan`. `hE`: ACCEPTED (Riemann mapping
theorem for the exterior of a full continuum). `hCF`: ACCEPTED, see its definition. `hD`:
ACCEPTED,
see `Essential`. `M : Marked` is the conclusion of [Jas26a, Theorem 2.5], NEW. -/
theorem marks_of_marked (hS : Annul.Schoenflies) (hBJ : BasinJordan) (hE : Annul.ExtRiemann)
    (hCF : Pseudo.CollapseFact) {a : ℂ} {F : ℂ → ℂ} {U : Set ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p]
    {K : ℕ → Set ℂ}
    (H : Height.PlanarPair F U x₀) (C : Height.PrimitiveCycle F U x₀ p K) {N : ℕ} (hN : 1 ≤ N)
        (M : Height.Marked a F U p K N) (φ : Set ℂ → ℂ → ℂ) {lw : ZMod p → ℝ} {Cerr : ℝ}
    {D : Surf.Canon U (Surf.KK K p) lw Cerr} (hD : Essential D) :
    ∃ V W φ₁ Θ φ' Θ' h k hh kk T x, Sides a p F x₀ U (Surf.KK K p) N V W φ₁ Θ φ' Θ' ∧ Mk a p F U
        (Surf.KK K p) N h k hh kk T ∧ ArcMarks hS hBJ φ M.model D k x := by
  obtain ⟨V, W, φ₁, Θ, φ', Θ', S⟩ := exists_sides hS hBJ hE hCF H C (N := N) M.model
  obtain ⟨h, k, hh, kk, T, m⟩ := exists_marking hS hBJ H C hN M S
  obtain ⟨x, hx⟩ := exists_mark hS hBJ φ M.model hD m S
  exact ⟨V, W, φ₁, Θ, φ', Θ', h, k, hh, kk, T, x, S, m, hx⟩
end MLC.AlignM
end
