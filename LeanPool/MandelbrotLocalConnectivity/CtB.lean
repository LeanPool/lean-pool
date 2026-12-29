/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtA

/-!
# The count of the leaves: the Galois cover

The structure `Cover` and [Jas26a, Lemmas 3.7 to 3.9] (`Cover.encard_label_le`,
`Cover.exists_disjoint_buffers`, `Cover.multiplicity`), for `τ` critical values in each island and
degree at most `d`.
[Jas26a] has `τ = 8`, `d = 2 ^ 8` (`MLC/WalksB.lean`); `notes-review/AL-average.md`, section 3,
uses other numbers.
-/

@[expose] public section

open Set MeasureTheory ENNReal
open scoped Finset
open MLC.Walks

noncomputable section
namespace MLC.Ct

open scoped Classical in
/-- The Galois closure `G = g ∘ ϖ : Σ → U` (Sections 3.5 to 3.7), described by the monodromy group
`Mon` of `g`,
which is its deck group. `T D v e` bounds the number of classes of disjoint arcs, relative to one
forbidden
point on each circle, in a surface made of `v` islands of degree at most `D` and `e` classes of
segments; it is a
parameter so that it is fixed before `p`. -/
structure Cover {p : ℕ} [NeZero p] {τ d : ℕ} {κ w Wout Cerr : ℝ} (B : Base p τ d κ w Wout Cerr)
    (T : ℕ → ℕ → ℕ → ℕ) where
  /-- base sheet: `ϖ` is `g ↦ g x₀` on the fibre `Mon` -/
  x₀ : B.Sheet
  /-- the degree of `ϖ`. It depends on `p`, and cancels in the end -/
  e : ℕ
  /-- `2^N e = |Mon|` -/
  e_eq : e * Nat.card B.Sheet = Nat.card B.Mon
  /-- islands, the components of `G⁻¹(B)` -/
  Isl : Type
  /-- the island over `B_i` that contains the point `g` of the fibre -/
  isl : ZMod p → B.Mon → Isl
  /-- islands over `B_i` are the cosets of the local monodromy group. `ACCEPTED` ([KL09b, Prop.
  3.1], covering
  theory) -/
  isl_eq : ∀ i g g', isl i g = isl i g' ↔ ∃ h ∈ B.H i, (g' : Equiv.Perm B.Sheet) = h * g
  /-- every island contains a point of the fibre -/
  isl_surj : ∀ I, ∃ i g, isl i g = I
  /-- the deck group acts on the islands -/
  [actIsl : MulAction B.Mon Isl]
  /-- deck transformations act on the fibre from the other side -/
  smul_isl : ∀ (σ : B.Mon) i g, σ • isl i g = isl i (g * σ⁻¹)
  /-- the disk below an island -/
  down : Isl → B.Disk
  /-- `ϖ` maps islands to disks -/
  down_isl : ∀ i g, down (isl i g) = B.dk i ((g : Equiv.Perm B.Sheet) x₀)
  /-- oriented classes of non-trivial segments in `Σ°` -/
  USeg : Type
  /-- the deck group acts on the segments -/
  [actUSeg : MulAction B.Mon USeg]
  /-- reversal of the orientation -/
  rev : USeg → USeg
  /-- bookkeeping -/
  smul_rev : ∀ (σ : B.Mon) s, σ • rev s = rev (σ • s)
  /-- initial island -/
  uSrc : USeg → Isl
  /-- final island -/
  uTgt : USeg → Option Isl
  /-- image under `ϖ` -/
  sdown : USeg → B.Seg
  /-- `ϖ` maps ends to ends -/
  uSrc_down : ∀ s, down (uSrc s) = B.sSrc (sdown s)
  /-- `ϖ` maps ends to ends -/
  uTgt_down : ∀ s, (uTgt s).map down = B.sTgt (sdown s)
  /-- an arc has as many lifts at an island as the degree of the island. `ACCEPTED` (path lifting)
  -/
  lift_card_up : ∀ I α, {s | uSrc s = I ∧ B.proj (sdown s) = some α}.encard ≤ Nat.card (B.H (B.ov
      (down I)))
  /-- segments of the `a`-th lift `λTilde` of `λ`, for `(ℓ, a)`. They run over the same heights as
  those of `λ` -/
  useg : B.Leaf × Fin e → ℕ → USeg
  /-- `λTilde` lies over `λ` -/
  useg_down : ∀ ℓ n, n < B.slen ℓ.1 → sdown (useg ℓ n) = B.seg ℓ.1 n
  /-- as `Base.chain` -/
  uchain : ∀ ℓ n, n + 1 < B.slen ℓ.1 → uTgt (useg ℓ n) = some (uSrc (useg ℓ (n + 1)))
  /-- measurability, Appendix A.6 -/
  [borelLeaf : StandardBorelSpace B.Leaf]
  /-- the surface `Σ` -/
  Sg : Type
  /-- its σ-algebra -/
  [mSg : MeasurableSpace Sg]
  /-- it is countably separated -/
  [csSg : MeasurableSpace.CountablySeparated Sg]
  /-- the deck group acts on `Σ` -/
  [actSg : MulAction B.Mon Sg]
  /-- deck transformations are measurable -/
  smul_meas : ∀ σ : B.Mon, Measurable fun z : Sg => σ • z
  /-- area of the metric pulled back by `G` -/
  AS : Measure Sg
  /-- the base `U` -/
  Us : Type
  /-- its σ-algebra -/
  [mUs : MeasurableSpace Us]
  /-- its area -/
  AU : Measure Us
  /-- the Galois branched cover -/
  G : Sg → Us
  /-- measurability -/
  G_meas : Measurable G
  /-- deck transformations preserve the fibres of `G` -/
  G_smul : ∀ (σ : B.Mon) z, G (σ • z) = G z
  /-- `G` is Galois. `ACCEPTED` (Galois closure) -/
  G_trans : ∀ z z', G z = G z' → ∃ σ : B.Mon, σ • z = z'
  /-- area formula for `G`. `ACCEPTED` -/
  area_eq : ∀ S, MeasurableSet S → AS S = ∫⁻ y, ((S ∩ G ⁻¹' {y}).encard : ℝ≥0∞) ∂AU
  /-- the family of all lifts `λTilde`, through `φ = ι ∘ ϖ`; `e` copies of the mass. `ACCEPTED`,
  as `Base.flow` -/
  uflow : Flow (B.μ.prod (Measure.count : Measure (Fin e))) AS (ENNReal.ofReal κ)
  /-- heights over which `λTilde` runs -/
  udom : B.Leaf × Fin e → Set ℝ
  /-- bookkeeping -/
  piece_udom : ∀ ℓ n, n < B.slen ℓ.1 → B.piece ℓ.1 n ⊆ udom ℓ
  /-- the paths `λTilde` are embedded and pairwise disjoint. `NEW` (Section 3.2), elementary -/
  uinj : InjOn uflow.pos {z | z.2 ∈ udom z.1}
  /-- 2.3(a): metrics on the base for the arcs of `S`. `ACCEPTED` -/
  utest : ∀ α, ∃ ρ : Us → ℝ≥0∞, Measurable ρ ∧ ∫⁻ y, ρ y ^ 2 ∂AU ≤ ENNReal.ofReal (B.X α + 3) ∧
    ∀ ℓ n, n < B.slen ℓ.1 → B.proj (B.seg ℓ.1 n) = some α → 1 ≤ uflow.len (ρ ∘ G) ℓ (B.piece ℓ.1 n)
  /-- `|∇x|` on the union of the paths in `L`, for the flat coordinate `x` transverse to the
  leaves -/
  grad : Set (B.Leaf × Fin e) → Sg → ℝ≥0∞
  /-- measurability -/
  grad_meas : ∀ L, MeasurableSet L → Measurable (grad L)
  /-- flat height at most 1 and dilatation `κ`: `∫ |∇x|² ≤ κ · mass`. `ACCEPTED` -/
  grad_energy : ∀ L, MeasurableSet L →
    ∫⁻ z, grad L z ^ 2 ∂AS ≤ ENNReal.ofReal κ * (B.μ.prod Measure.count) L
  /-- area formula for `(x, x')`: the pairs that intersect. `ACCEPTED` -/
  coarea : ∀ L L', MeasurableSet L → MeasurableSet L' → ∀ γ : B.Mon,
    ((B.μ.prod Measure.count).prod (B.μ.prod Measure.count))
      {z | z.1 ∈ L ∧ z.2 ∈ L' ∧ ∃ y ∈ udom z.1, ∃ y' ∈ udom z.2,
        uflow.pos (z.1, y) = γ • uflow.pos (z.2, y')} ≤ ∫⁻ x, grad L x * grad L' (γ⁻¹ • x) ∂AS
  /-- homotopy classes relative to the forbidden points -/
  Cls : Type
  /-- class of the prefix `C_j` in `Σ \ int R` without the islands other than `I_1, …, I_{j-1}` -/
  pcls : ℕ → B.Leaf × Fin e → Cls
  /-- class of the `j`-th terminal segment in `Σ°` -/
  lcls : ℕ → B.Leaf × Fin e → Cls
  /-- position of the starting point on its circle minus the forbidden point -/
  coord : B.Leaf × Fin e → ℝ
  /-- measurability -/
  coord_meas : Measurable coord
  /-- paths from one circle with one starting point agree, since the paths are disjoint -/
  coord_inj : ∀ (m : ℕ) (a : ℕ → ℝ) ℓ ℓ', ℓ.1 ∈ B.Long m a → ℓ'.1 ∈ B.Long m a → 1 ≤ m →
    vis uSrc uTgt (useg ℓ) 0 = vis uSrc uTgt (useg ℓ') 0 → pcls 1 ℓ = pcls 1 ℓ' → coord ℓ =
        coord ℓ' → ℓ = ℓ'
  /-- Appendix A.6 -/
  meas_label : ∀ (m : ℕ) (a : ℕ → ℝ) (I₀ : Option Isl) (h : Fin m → Option Isl) (c c' : Fin m →
      Cls),
    MeasurableSet {ℓ | ℓ.1 ∈ B.Long m a ∧ vis uSrc uTgt (useg ℓ) 0 = I₀ ∧
      ∀ j : Fin m, vis uSrc uTgt (useg ℓ) (hit (vis uSrc uTgt (useg ℓ)) (j + 1)) = h j ∧
        pcls (j + 1) ℓ = c j ∧ lcls (j + 1) ℓ = c' j}
  /-- Appendix A.6 -/
  meas_term : ∀ (m : ℕ) (a : ℕ → ℝ) k, 1 ≤ k → k ≤ m →
    MeasurableSet {z : (B.Leaf × Fin e) × ℝ | z.1.1 ∈ B.Long m a ∧
      z.2 ∈ B.piece z.1.1 (hit (vis uSrc uTgt (useg z.1)) k - 1)}
  /-- second half of the proof of **Lemma 3.7**: a finite sample of paths lies in a surface `Σ'`
  of bounded
  topology, which carries at most `6g + 4b + 3n₀ - 6` classes. `NEW` as written, by textbook
  surface topology -/
  topo : ∀ (m : ℕ) (a : ℕ → ℝ) (I₀ : Isl) (h : Fin m → Option Isl) (P : Finset (B.Leaf × Fin e))
    (V : Finset Isl) (E : Finset USeg) (D : ℕ),
    (∀ I ∈ V, Nat.card (B.H (B.ov (down I))) ≤ D) →
    (∀ ℓ ∈ P, ℓ.1 ∈ B.Long m a ∧ vis uSrc uTgt (useg ℓ) 0 = some I₀ ∧
      (∀ j : Fin m, vis uSrc uTgt (useg ℓ) (hit (vis uSrc uTgt (useg ℓ)) (j + 1)) = h j) ∧
      met (vis uSrc uTgt (useg ℓ)) (hit (vis uSrc uTgt (useg ℓ)) m) ⊆ V ∧
      ∀ n < hit (vis uSrc uTgt (useg ℓ)) m, useg ℓ n ∈ E) →
    ∀ j, 1 ≤ j → j ≤ m → #(P.image (pcls j)) ≤ T D #V #E ∧ #(P.image (lcls j)) ≤ T D #V #E
  /-- the topology in the proof of **Lemma 3.9**. Two flanked paths `f`, `f'` have a common point
  on their `k`-th
  terminal segments after the deck transformation `γ`, and the four buffer paths `g₁`, `g₂`, `γ
  g₁'`, `γ g₂'` are
  disjoint. Then the little rectangles overlap, one vertical side of one is vertical in the other,
  so the unoriented
  classes agree. If the orientations agree, that side is traced back (`Trace`). `ACCEPTED` [KL09b,
  Lemmas 2.1, 2.9,
  2.11, Prop. 2.12] for the rectangles; the tracing argument is `NEW`, p. 23.

  [KL09b, Lemma 2.1] assumes that the surface is connected and not an annulus. The surfaces are
  the components that carry
  the prefixes `C_j` and the terminal segments of the six paths. The hypothesis `JoinsDistinct`
  says that each of these joins
  two different islands. The third boundary circle is the outer one: every component of `Σ°`, and
  of `Σ°` with islands filled,
  meets `G⁻¹(∂U)` ([Jas26a, Lemma 3.6]). That is a property of the surface `Σ`, not visible in the
  data of this structure, so
  whoever constructs a `Cover` has to use it here -/
  crossing : ∀ (m : ℕ) (a : ℕ → ℝ) (k : ℕ) (γ : B.Mon) (f g₁ g₂ f' g₁' g₂' : B.Leaf × Fin e),
    1 ≤ k → k ≤ m →
    (∀ g ∈ ({f, g₁, g₂, f', g₁', g₂'} : Set (B.Leaf × Fin e)), g.1 ∈ B.Long m a) →
    (∀ g ∈ ({f, g₁, g₂, f', g₁', g₂'} : Set (B.Leaf × Fin e)), JoinsDistinct (vis uSrc uTgt (useg
        g)) k) →
    (∀ g ∈ ({g₁, g₂} : Set (B.Leaf × Fin e)), ∀ g' ∈ ({f} : Set (B.Leaf × Fin e)),
      vis uSrc uTgt (useg g) 0 = vis uSrc uTgt (useg g') 0 ∧ ∀ j, 1 ≤ j → j ≤ m →
        vis uSrc uTgt (useg g) (hit (vis uSrc uTgt (useg g)) j) =
          vis uSrc uTgt (useg g') (hit (vis uSrc uTgt (useg g')) j) ∧
        pcls j g = pcls j g' ∧ lcls j g = lcls j g') →
    (∀ g ∈ ({g₁', g₂'} : Set (B.Leaf × Fin e)), ∀ g' ∈ ({f'} : Set (B.Leaf × Fin e)),
      vis uSrc uTgt (useg g) 0 = vis uSrc uTgt (useg g') 0 ∧ ∀ j, 1 ≤ j → j ≤ m →
        vis uSrc uTgt (useg g) (hit (vis uSrc uTgt (useg g)) j) =
          vis uSrc uTgt (useg g') (hit (vis uSrc uTgt (useg g')) j) ∧
        pcls j g = pcls j g' ∧ lcls j g = lcls j g') →
    coord g₁ < coord f → coord f < coord g₂ → coord g₁' < coord f' → coord f' < coord g₂' →
    (∀ g ∈ ({g₁, g₂} : Set (B.Leaf × Fin e)), ∀ g' ∈ ({g₁', g₂'} : Set (B.Leaf × Fin e)),
      ¬ ∃ y ∈ udom g, ∃ y' ∈ udom g', uflow.pos (g, y) = γ • uflow.pos (g', y')) →
    (∃ y ∈ B.piece f.1 (hit (vis uSrc uTgt (useg f)) k - 1),
      ∃ y' ∈ B.piece f'.1 (hit (vis uSrc uTgt (useg f')) k - 1),
        uflow.pos (f, y) = γ • uflow.pos (f', y')) →
    (useg f (hit (vis uSrc uTgt (useg f)) k - 1) = γ • useg f' (hit (vis uSrc uTgt (useg f'))
        k - 1) ∨
      useg f (hit (vis uSrc uTgt (useg f)) k - 1) =
        rev (γ • useg f' (hit (vis uSrc uTgt (useg f')) k - 1))) ∧
    (useg f (hit (vis uSrc uTgt (useg f)) k - 1) = γ • useg f' (hit (vis uSrc uTgt (useg f'))
        k - 1) →
      (∃ g' ∈ ({g₁', g₂'} : Set (B.Leaf × Fin e)),
        Trace (fun n => (vis uSrc uTgt (useg g') n).map (γ • ·)) (vis uSrc uTgt (useg g₁) 0)
          (fun j => vis uSrc uTgt (useg g₁) (hit (vis uSrc uTgt (useg g₁)) j)) k) ∨
      ∃ g ∈ ({g₁, g₂} : Set (B.Leaf × Fin e)),
        Trace (vis uSrc uTgt (useg g)) ((vis uSrc uTgt (useg g₁') 0).map (γ • ·))
          (fun j => (vis uSrc uTgt (useg g₁') (hit (vis uSrc uTgt (useg g₁')) j)).map (γ • ·)) k)

attribute [instance] Cover.actIsl Cover.actUSeg Cover.mSg Cover.csSg Cover.actSg Cover.mUs

lemma Base.H_le_Mon {p : ℕ} [NeZero p] {τ d : ℕ} {κ w Wout Cerr : ℝ}
    (B : Base p τ d κ w Wout Cerr) (i : ZMod p) : B.H i ≤ B.Mon :=
  Subgroup.closure_mono (image_mono fun _ hk => hk.1)

namespace Cover
variable {p : ℕ} [NeZero p] {τ d : ℕ} {κ w Wout Cerr : ℝ} {B : Base p τ d κ w Wout Cerr}
  {T : ℕ → ℕ → ℕ → ℕ} (C : Cover B T)

/-- A lift of a trimmed lift to `Σ`. -/
abbrev Up := B.Leaf × Fin C.e

/-- Mass upstairs. -/
def μu : Measure C.Up := B.μ.prod Measure.count

instance : IsFiniteMeasure C.μu := by unfold μu; infer_instance

/-- The sequence of island visits of a leaf of the upward family. -/
def uvis (ℓ : C.Up) : ℕ → Option C.Isl := vis C.uSrc C.uTgt (C.useg ℓ)

lemma e_pos : 0 < C.e := by
  rcases Nat.eq_zero_or_pos C.e with h | h
  · have := C.e_eq
    rw [h, zero_mul] at this
    exact absurd this.symm Nat.card_pos.ne'
  · exact h

lemma uvis_zero (ℓ : C.Up) : C.uvis ℓ 0 = some (C.uSrc (C.useg ℓ 0)) := rfl

lemma uvis_eq (ℓ : C.Up) {n : ℕ} (hn : n < B.slen ℓ.1) :
    C.uvis ℓ n = some (C.uSrc (C.useg ℓ n)) := by
  cases n with
  | zero => rfl
  | succ n => exact C.uchain ℓ n hn

lemma uvis_down (ℓ : C.Up) {n : ℕ} (hn : n ≤ B.slen ℓ.1) :
    (C.uvis ℓ n).map C.down = B.dvis ℓ.1 n := by
  cases n with
  | zero =>
    rw [uvis_zero, Option.map_some, C.uSrc_down, C.useg_down ℓ 0 (B.slen_pos _)]
    rfl
  | succ n =>
    change (C.uTgt (C.useg ℓ n)).map C.down = B.sTgt (B.seg ℓ.1 n)
    rw [C.uTgt_down, C.useg_down ℓ n (by omega)]

lemma card_met_le (ℓ : C.Up) {n : ℕ} (hn : n ≤ B.slen ℓ.1) :
    #(met (B.dvis ℓ.1) n) ≤ #(met (C.uvis ℓ) n) := by
  classical
  refine le_trans (Finset.card_le_card fun Y hY => ?_) (Finset.card_image_le (f := C.down))
  obtain ⟨k, hk, h⟩ := mem_met.1 hY
  rw [← C.uvis_down ℓ (hk.trans hn), Option.map_eq_some_iff] at h
  obtain ⟨I, hI, hY⟩ := h
  exact Finset.mem_image.2 ⟨I, mem_met.2 ⟨k, hk, hI⟩, hY⟩

section Long
variable {m : ℕ} {a : ℕ → ℝ} {ℓ : C.Up}

lemma reach_down (h : ℓ.1 ∈ B.Long m a) : hit (B.dvis ℓ.1) m ≤ B.slen ℓ.1 := by
  obtain ⟨n, hn, hc⟩ := h.2; exact (hit_le hc).trans hn

lemma reach_up (h : ℓ.1 ∈ B.Long m a) : ∃ n, m + 1 ≤ #(met (C.uvis ℓ) n) := by
  obtain ⟨n, hn, hc⟩ := h.2; exact ⟨n, hc.trans (C.card_met_le ℓ hn)⟩

/-- `λTilde` reaches its `m`-th new island no later than `λ` reaches its `m`-th new disk. -/
lemma hit_up_le (h : ℓ.1 ∈ B.Long m a) : hit (C.uvis ℓ) m ≤ hit (B.dvis ℓ.1) m := by
  obtain ⟨n, hn, hc⟩ := h.2
  exact hit_le ((le_card_hit ⟨n, hc⟩).trans (C.card_met_le ℓ (reach_down C h)))

lemma hit_up_le_len (h : ℓ.1 ∈ B.Long m a) : hit (C.uvis ℓ) m ≤ B.slen ℓ.1 :=
  (C.hit_up_le h).trans (C.reach_down h)

/-- All segments used up to that time are allowed for the last cutoff. -/
lemma allowed_up (ha : Antitone a) (h : ℓ.1 ∈ B.Long m a) {n : ℕ}
    (hn : n < hit (C.uvis ℓ) m) : B.Allowed (a m) (C.sdown (C.useg ℓ n)) :=
  by
  classical
  have h1 : n < hit (B.dvis ℓ.1) m := hn.trans_le (C.hit_up_le h)
  have h2 : n < B.slen ℓ.1 := h1.trans_le (C.reach_down h)
  have h3 : #(met (B.dvis ℓ.1) n) ≤ m := lt_of_lt_hit h1
  have h4 : B.Allowed (a #(met (B.dvis ℓ.1) n)) (B.seg ℓ.1 n) := by
    by_contra hc
    exact h.1 ⟨n, h2, h3, hc⟩
  obtain ⟨α, h5, h6⟩ := h4
  exact
    ⟨α, by rw [C.useg_down ℓ n h2, h5],
      (mul_le_mul_of_nonneg_right (ha h3) B.w_pos.le).trans h6⟩

/-- `λTilde` does not return to its starting island. -/
lemma no_return (hm : 1 ≤ m) (h : ℓ.1 ∈ B.Long m a) {n : ℕ} (h1 : 1 ≤ n)
    (hn : n ≤ hit (C.uvis ℓ) m) : C.uvis ℓ n ≠ C.uvis ℓ 0 :=
  by
  intro he
  have hs := C.hit_up_le_len h
  have h2 := congrArg (Option.map C.down) he
  rw [C.uvis_down ℓ (hn.trans hs), C.uvis_down ℓ (Nat.zero_le _), B.dvis_zero] at h2
  rcases Nat.lt_or_ge n (B.slen ℓ.1) with h3 | h3
  · rw [B.dvis_eq _ h3] at h2
    exact B.trim _ n h1 h3 _ (Option.some.inj h2)
  · have h4 := C.hit_up_le h
    have h5 := C.reach_down h
    obtain rfl : n = hit (B.dvis ℓ.1) m := by omega
    obtain ⟨n', -, hc⟩ := h.2
    exact (hits_ne_start ⟨n', hc⟩ (B.dvis_zero _) hm).2 h2

/-- The prefixes and terminal segments of `λTilde` join different islands. -/
lemma joinsDistinct (h : ℓ.1 ∈ B.Long m a) {k : ℕ} (hk : k ≤ m) :
    JoinsDistinct (C.uvis ℓ) k := by
  intro j hj hjk
  have hr : ∃ n, j + 1 ≤ #(met (C.uvis ℓ) n) := (C.reach_up h).imp fun n hn => by omega
  obtain ⟨h1, h2⟩ := hits_ne_start hr (C.uvis_zero ℓ) hj
  obtain ⟨x, h3, h4⟩ := hit_new hj hr
  have h5 := hit_pos hj hr
  have h6 : hit (C.uvis ℓ) j ≤ hit (C.uvis ℓ) m :=
    hit_le (by have := le_card_hit (C.reach_up h); omega)
  have h7 := C.hit_up_le_len h
  refine
    ⟨by rw [uvis_zero]; rfl, h1, by rw [C.uvis_eq ℓ (by omega)]; rfl, (by
      rw [uvis_zero]
      exact h2), fun he => h4 ?_⟩
  exact mem_met.2 ⟨_, le_rfl, he.symm.trans h3⟩

end Long

/-! ### Degrees and starting islands -/

/-- Starting islands: those over primary disks. -/
def IsStart (I : C.Isl) : Prop := ∃ i, C.down I = B.prim i

/-- Regular points over `B_i` in the starting islands: `e · deg(Y_i) ≤ d e`. -/
lemma encard_start_pts (i : ZMod p) :
    ∃ o : ℕ,
      o ≤ d ∧
        o ≤ Nat.card (B.H i) ∧
          {g : B.Mon | C.down (C.isl i g) = B.prim i}.encard ≤ (o * C.e : ℕ) :=
  by
  obtain ⟨x₁, hx₁⟩ := B.dk_surj (B.prim i)
  rw [B.over_prim] at hx₁
  refine ⟨(MulAction.orbit (B.H i) x₁).ncard, B.orbit_le i x₁, ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq]
    exact
      Nat.card_le_card_of_surjective
        (fun h : B.H i => (⟨h • x₁, MulAction.mem_orbit _ _⟩ : MulAction.orbit (B.H i) x₁))
        (by rintro ⟨y, h, rfl⟩; exact ⟨h, rfl⟩)
  have hsub :
    {g : B.Mon | C.down (C.isl i g) = B.prim i} ⊆
      ⋃ x ∈ MulAction.orbit (B.H i) x₁, {g : B.Mon | (g : Equiv.Perm B.Sheet) C.x₀ = x} :=
    by
    intro g hg
    rw [Set.mem_ofPred_eq, C.down_isl, ← hx₁, eq_comm, B.dk_eq] at hg
    exact mem_iUnion₂.2 ⟨_, hg, rfl⟩
  refine (encard_le_encard hsub).trans (encard_biUnion_le ?_ fun x _ => ?_)
  · rw [(Set.toFinite (MulAction.orbit (B.H i) x₁)).cast_ncard_eq]
  · -- a coset of the stabilizer, of order `e`
    have hstab : Nat.card (MulAction.stabilizer B.Mon C.x₀) = C.e :=
      by
      have h1 : MulAction.orbit B.Mon C.x₀ = univ :=
        eq_univ_of_forall fun y =>
          by
          obtain ⟨h, hh, hy⟩ := B.trans C.x₀ y
          exact ⟨⟨h, hh⟩, hy⟩
      have h2 := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup B.Mon C.x₀)
      rw [Nat.card_prod, h1, Nat.card_univ, ← C.e_eq, mul_comm C.e] at h2
      have : Nonempty B.Sheet := ⟨C.x₀⟩
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
    rcases ({g : B.Mon | (g : Equiv.Perm B.Sheet) C.x₀ = x}).eq_empty_or_nonempty with h |
      ⟨k, hk⟩
    · rw [h]; simp
    · rw [Set.encard_le_coe_iff_finite_ncard_le]
      refine ⟨Set.toFinite _, ?_⟩
      rw [← hstab, ← Nat.card_coe_set_eq]
      refine
        Nat.card_le_card_of_injective
          (fun g => (⟨k⁻¹ * g.val, ?_⟩ : MulAction.stabilizer B.Mon C.x₀)) ?_
      · rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
        exact g.property.trans hk.symm
      · intro g g' h
        exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h))

/-- There are at most `e p` starting islands. -/
lemma encard_start_le : {I | C.IsStart I}.encard ≤ (p * C.e : ℕ) :=
  by
  have h1 : {I | C.IsStart I} ⊆ ⋃ i ∈ (univ : Set (ZMod p)), {I | C.down I = B.prim i} := by
    rintro I ⟨i, hi⟩; exact mem_iUnion₂.2 ⟨i, mem_univ _, hi⟩
  refine (encard_le_encard h1).trans (encard_biUnion_le ?_ fun i _ => ?_)
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card]
  obtain ⟨o, -, ho, hA⟩ := C.encard_start_pts i
  obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hA
  have hg : ∀ I : {I | C.down I = B.prim i}, ∃ g, C.isl i g = I :=
    by
    rintro ⟨I, hI⟩
    obtain ⟨j, g, rfl⟩ := C.isl_surj I
    have := congrArg B.ov hI
    rw [C.down_isl, B.over_dk, B.over_prim] at this
    subst this; exact ⟨g, rfl⟩
  choose g hg using hg
  let ψ : {I | C.down I = B.prim i} × B.H i → {g : B.Mon | C.down (C.isl i g) = B.prim i} :=
    fun q =>
    ⟨⟨q.2.val, B.H_le_Mon i q.2.property⟩ * g q.1,
      by
      have : C.isl i (g q.1) = C.isl i (⟨q.2.val, B.H_le_Mon i q.2.property⟩ * g q.1) :=
        (C.isl_eq _ _ _).2 ⟨_, q.2.property, rfl⟩
      rw [Set.mem_ofPred_eq, ← this, hg]; exact q.1.property⟩
  have hψ : Function.Injective ψ :=
    by
    rintro ⟨I, h⟩ ⟨I', h'⟩ he
    have he' := congrArg Subtype.val he
    have e1 : ∀ q : {I | C.down I = B.prim i} × B.H i, C.isl i (ψ q).val = q.1 := fun q => by
      rw [← hg q.1]; exact ((C.isl_eq _ _ _).2 ⟨_, q.2.property, rfl⟩).symm
    have hI : I = I' := Subtype.ext (by rw [← e1 (I, h), ← e1 (I', h'), he'])
    subst hI
    have := mul_right_cancel he'
    exact
      Prod.ext rfl (Subtype.ext (congrArg (fun z : B.Mon => (z : Equiv.Perm B.Sheet)) this))
  have := hfin.to_subtype
  have hH : 0 < Nat.card (B.H i) := Nat.card_pos
  have : Finite ({I | C.down I = B.prim i} × B.H i) := Finite.of_injective ψ hψ
  have : Finite {I | C.down I = B.prim i} :=
    Finite.of_injective (fun I => (I, (1 : B.H i))) fun _ _ h => (Prod.ext_iff.1 h).1
  have h2 := Nat.card_le_card_of_injective ψ hψ
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h2
  refine Set.encard_le_coe_iff_finite_ncard_le.2 ⟨Set.toFinite _, ?_⟩
  refine Nat.le_of_mul_le_mul_right (h2.trans (hcard.trans ?_)) hH
  rw [mul_comm]; exact Nat.mul_le_mul_left _ ho

/-- At most `d e` deck transformations carry a given island back to a starting island. -/
lemma encard_deck_le (I : C.Isl) : {σ : B.Mon | C.IsStart (σ⁻¹ • I)}.encard ≤ (d * C.e : ℕ) := by
  obtain ⟨i, g, rfl⟩ := C.isl_surj I
  obtain ⟨o, ho, -, hA⟩ := C.encard_start_pts i
  have h1 : (fun σ => g * σ) '' {σ : B.Mon | C.IsStart (σ⁻¹ • C.isl i g)} ⊆
      {g : B.Mon | C.down (C.isl i g) = B.prim i} := by
    rintro _ ⟨σ, ⟨j, hj⟩, rfl⟩
    rw [C.smul_isl, inv_inv] at hj
    have := congrArg B.ov hj
    rw [C.down_isl, B.over_dk, B.over_prim] at this
    subst this; exact hj
  rw [← (mul_right_injective g).encard_image]
  refine (encard_le_encard h1).trans (hA.trans ?_)
  exact_mod_cast Nat.mul_le_mul_right _ ho

lemma isStart (ℓ : C.Up) : C.IsStart (C.uSrc (C.useg ℓ 0)) :=
  ⟨B.start ℓ.1, by rw [C.uSrc_down, C.useg_down ℓ 0 (B.slen_pos _), B.seg_start]⟩

end Cover


/-! ### Lemma 3.7 : the number of bundles from one island -/

/-- Islands within `m` steps of `R`. -/
def ballBound (d τ m : ℕ) (a : ℝ) : ℕ := ∑ k ∈ Finset.range (m + 1), (nb a * (dS d τ)) ^ k

/-- Bound for the number of classes of prefixes, or of terminal segments, of one index. -/
def clsBound (d τ : ℕ) (T : ℕ → ℕ → ℕ → ℕ) (m : ℕ) (a : ℝ) : ℕ :=
  ∑ v ∈ Finset.range (ballBound d τ m a + 1),
    ∑ e ∈ Finset.range (ballBound d τ m a * (nb a * (dS d τ)) + 1), T (dS d τ) v e

/-- `C(m, d, a_m)` of Lemma 3.7. -/
def bundleBound (d τ : ℕ) (T : ℕ → ℕ → ℕ → ℕ) (m : ℕ) (a : ℝ) : ℕ :=
  ballBound d τ m a ^ m * (clsBound d τ T m a ^ m * clsBound d τ T m a ^ m)

namespace Cover
variable {p : ℕ} [NeZero p] {τ d : ℕ} {κ w Wout Cerr : ℝ} {B : Base p τ d κ w Wout Cerr}
  {T : ℕ → ℕ → ℕ → ℕ} (C : Cover B T)

/-- The `j`-th first hit. -/
def uhit (ℓ : C.Up) (j : ℕ) : Option C.Isl := C.uvis ℓ (hit (C.uvis ℓ) j)

/-- The data that define a bundle. -/
abbrev Label (m : ℕ) := Option C.Isl × (Fin m → Option C.Isl) × (Fin m → C.Cls) × (Fin m → C.Cls)

/-- The bundle of a path. -/
def label (m : ℕ) (ℓ : C.Up) : C.Label m :=
  (C.uvis ℓ 0, fun j => C.uhit ℓ (j + 1), fun j => C.pcls (j + 1) ℓ, fun j => C.lcls (j + 1) ℓ)

/-- The lifts of the leaves of Proposition 3.10. -/
def LongU (m : ℕ) (a : ℕ → ℝ) : Set C.Up := {ℓ | ℓ.1 ∈ B.Long m a}

lemma clsBound_ge (T : ℕ → ℕ → ℕ → ℕ) {m : ℕ} {a : ℝ} {v e : ℕ} (hv : v ≤ ballBound d τ m a)
    (he : e ≤ ballBound d τ m a * (nb a * (dS d τ))) :
    T (dS d τ) v e ≤ clsBound d τ T m a :=
  (Finset.single_le_sum (f := fun e => T (dS d τ) v e) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le he))).trans
    (Finset.single_le_sum (f := fun v =>
      ∑ e ∈ Finset.range (ballBound d τ m a * (nb a * (dS d τ)) + 1), T (dS d τ) v e)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hv)))

lemma encard_out_up_le {a : ℝ} (ha : 0 < a) (I : C.Isl) :
    {s | C.uSrc s = I ∧ B.Allowed a (C.sdown s)}.encard ≤ (nb a * (dS d τ) : ℕ) :=
  by
  have h1 :
    {s | C.uSrc s = I ∧ B.Allowed a (C.sdown s)} ⊆
      ⋃
        α ∈
          ((Finset.univ.filter fun α => B.asrc α = B.ov (C.down I) ∧ a * w ≤ B.X α :
              Finset B.Arc) :
            Set B.Arc),
        {s | C.uSrc s = I ∧ B.proj (C.sdown s) = some α} :=
    by
    rintro s ⟨hs, α, hα, hX⟩
    refine mem_iUnion₂.2 ⟨α, ?_, hs, hα⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨by rw [B.proj_src _ α hα, ← C.uSrc_down, hs], hX⟩
  refine (encard_le_encard h1).trans (encard_biUnion_le ?_ fun α _ => ?_)
  · rw [encard_coe_eq_coe_finsetCard]; exact_mod_cast B.card_big_src ha _
  · exact (C.lift_card_up I α).trans (by exact_mod_cast B.card_H_le _)

/-- **Lemma 3.7.** The paths from one starting island fall into at most `C(m, d, a_m)` bundles. -/
theorem encard_label_le {m : ℕ} {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) (I₀ : C.Isl) :
    (C.label m '' {ℓ | ℓ ∈ C.LongU m a ∧ C.uvis ℓ 0 = some I₀}).encard ≤ (bundleBound d τ T m (a
        m) : ℕ) := by
  classical
  -- the islands and the segments that can occur
  set ok : C.USeg → Prop := fun s => B.Allowed (a m) (C.sdown s)
  set Vs : Set C.Isl := ⋃ k ∈ Finset.range (m + 1), Reach C.uSrc C.uTgt ok {I₀} k
  have hVs : Vs.encard ≤ (ballBound d τ m (a m) : ℕ) := by
    refine (encard_reach_lt_le (a := 1) (q := nb (a m) * (dS d τ)) (by simp)
      (fun I => C.encard_out_up_le (ha m) I) (m + 1)).trans ?_
    simp [ballBound]
  set Es : Set C.USeg := ⋃ I ∈ Vs, {s | C.uSrc s = I ∧ ok s}
  have hEs : Es.encard ≤ (ballBound d τ m (a m) * (nb (a m) * (dS d τ)) : ℕ) :=
    encard_biUnion_le hVs fun I _ => C.encard_out_up_le (ha m) I
  obtain ⟨hVf, hVc⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hVs
  obtain ⟨hEf, hEc⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hEs
  rw [Set.ncard_eq_toFinset_card _ hVf] at hVc
  rw [Set.ncard_eq_toFinset_card _ hEf] at hEc
  have hused : ∀ ℓ ∈ C.LongU m a, C.uvis ℓ 0 = some I₀ →
      met (C.uvis ℓ) (hit (C.uvis ℓ) m) ⊆ hVf.toFinset ∧
      ∀ n < hit (C.uvis ℓ) m, C.useg ℓ n ∈ hEf.toFinset := by
    intro ℓ hℓ h0
    have hlen := C.hit_up_le_len hℓ
    have hc := card_hit (C.reach_up hℓ)
    have h0' : C.uSrc (C.useg ℓ 0) = I₀ := Option.some.inj h0
    have hmet : met (C.uvis ℓ) (hit (C.uvis ℓ) m) ⊆ hVf.toFinset := by
      intro I hI
      obtain ⟨k, hk, hk'⟩ := met_subset_reach (src := C.uSrc) (tgt := C.uTgt) (ok := fun _ => ok)
        (fun _ _ _ _ h => h) (f := C.useg ℓ) (n := hit (C.uvis ℓ) m)
        (fun i hi => C.uvis_eq ℓ (hi.trans_le hlen)) (fun i hi => C.allowed_up hanti hℓ hi) I hI
      rw [show #(met (vis C.uSrc C.uTgt (C.useg ℓ)) (hit (C.uvis ℓ) m)) = m + 1 from hc] at hk
      rw [h0'] at hk'
      exact hVf.mem_toFinset.2 (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), hk'⟩)
    refine ⟨hmet, fun n hn => hEf.mem_toFinset.2 (mem_iUnion₂.2 ⟨C.uSrc (C.useg ℓ n), ?_, rfl, ?_⟩)⟩
    · exact hVf.mem_toFinset.1 (hmet (mem_met.2 ⟨n, hn.le, C.uvis_eq ℓ (hn.trans_le hlen)⟩))
    · exact C.allowed_up hanti hℓ hn
  by_contra hcon
  rw [not_le] at hcon
  -- a finite sample
  obtain ⟨t, ht, htc⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hcon)
  have htf : t.Finite := finite_of_encard_eq_coe (k := bundleBound d τ T m (a m) + 1)
      (by rw [htc]; push_cast; rfl)
  obtain ⟨P, hP, hPt⟩ : ∃ P : Finset C.Up, (∀ ℓ ∈ P, ℓ ∈ C.LongU m a ∧ C.uvis ℓ 0 = some I₀) ∧
      htf.toFinset ⊆ P.image (C.label m) := by
    have : ∀ b : t, ∃ ℓ, (ℓ ∈ C.LongU m a ∧ C.uvis ℓ 0 = some I₀) ∧ C.label m ℓ = b :=
        fun b => ht b.property
    choose q hq using this
    have := htf.fintype
    refine ⟨Finset.univ.image q, fun ℓ hℓ => ?_, fun b hb => ?_⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hℓ; exact (hq b).1
    · have hb' := htf.mem_toFinset.1 hb
      exact Finset.mem_image.2 ⟨q ⟨b, hb'⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hq ⟨b,
          hb'⟩).2⟩
  have hcount : #(P.image (C.label m)) ≤ bundleBound d τ T m (a m) := by
    let Ph : (Fin m → Option C.Isl) → Finset C.Up := fun h => P.filter fun ℓ => (fun j : Fin m =>
        C.uhit ℓ (j + 1)) = h
    let Q : (Fin m → Option C.Isl) → Finset ((Fin m → C.Cls) × (Fin m → C.Cls)) := fun h =>
      (Fintype.piFinset fun j : Fin m => (Ph h).image (C.pcls (j + 1))) ×ˢ
        (Fintype.piFinset fun j : Fin m => (Ph h).image (C.lcls (j + 1)))
    have hsub : P.image (C.label m) ⊆
        (Fintype.piFinset fun _ : Fin m => hVf.toFinset.image some).biUnion fun h =>
          (Q h).image fun q => ((some I₀, h, q.1, q.2) : C.Label m) := by
      intro b hb
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨h1, h2⟩ := hP ℓ hℓ
      have hr := C.reach_up h1
      refine Finset.mem_biUnion.2 ⟨fun j : Fin m => C.uhit ℓ (j + 1), Fintype.mem_piFinset.2 fun j
          => ?_,
        Finset.mem_image.2 ⟨(fun j => C.pcls (j + 1) ℓ, fun j => C.lcls (j + 1) ℓ), ?_, ?_⟩⟩
      · have hj : ∃ n, (j + 1 : ℕ) + 1 ≤ #(met (C.uvis ℓ) n) := hr.imp fun n hn => by omega
        obtain ⟨I, hI, -⟩ := hit_new (by omega) hj
        refine Finset.mem_image.2 ⟨I, (hused ℓ h1 h2).1 (mem_met.2 ⟨_, ?_, hI⟩), hI.symm⟩
        exact hit_le ((show (j + 1 : ℕ) + 1 ≤ m + 1 by omega).trans (le_card_hit hr))
      · have hm : ℓ ∈ Ph fun j : Fin m => C.uhit ℓ (j + 1) := Finset.mem_filter.2 ⟨hℓ, rfl⟩
        exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => Finset.mem_image_of_mem _ hm,
          Fintype.mem_piFinset.2 fun j => Finset.mem_image_of_mem _ hm⟩
      · simp only [label]; rw [h2]
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _
      (clsBound d τ T m (a m) ^ m * clsBound d τ T m (a m) ^ m) fun h _ => ?_).trans ?_)
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
      have ht := C.topo m a I₀ h (Ph h) hVf.toFinset hEf.toFinset (dS d τ) (fun I _ => B.card_H_le
          _)
        (fun ℓ hℓ => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hℓ
          obtain ⟨h3, h4⟩ := hP ℓ h1
          exact ⟨h3, h4, fun j => congrFun h2 j, hused ℓ h3 h4⟩)
      have hT : T (dS d τ) #hVf.toFinset #hEf.toFinset ≤ clsBound d τ T m (a m) :=
          clsBound_ge T hVc hEc
      gcongr
      · refine (Finset.prod_le_pow_card (Finset.univ : Finset (Fin m)) _ (clsBound d τ T m (a m))
          fun (j : Fin m) _ =>
          ((ht (j + 1) (by omega) j.isLt).1.trans hT)).trans_eq (by rw [Finset.card_univ,
              Fintype.card_fin])
      · refine (Finset.prod_le_pow_card (Finset.univ : Finset (Fin m)) _ (clsBound d τ T m (a m))
          fun (j : Fin m) _ =>
          ((ht (j + 1) (by omega) j.isLt).2.trans hT)).trans_eq (by rw [Finset.card_univ,
              Fintype.card_fin])
    · rw [bundleBound, Fintype.card_piFinset]
      gcongr
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      exact Finset.card_image_le.trans hVc
  have h1 := (Finset.card_le_card hPt).trans hcount
  have h2 : (htf.toFinset.card : ℕ∞) = bundleBound d τ T m (a m) + 1 := by
    rw [← htc, htf.encard_eq_coe_toFinset_card]
  have h3 : #htf.toFinset = bundleBound d τ T m (a m) + 1 := by exact_mod_cast h2
  omega

/-- All bundles: at most `C(m, d, a_m) e p`. -/
theorem encard_label_all_le {m : ℕ} {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    (C.label m '' C.LongU m a).encard ≤ (p * C.e * bundleBound d τ T m (a m) : ℕ) := by
  have h1 : C.label m '' C.LongU m a ⊆
      ⋃ I ∈ {I | C.IsStart I}, C.label m '' {ℓ | ℓ ∈ C.LongU m a ∧ C.uvis ℓ 0 = some I} := by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact mem_iUnion₂.2 ⟨_, C.isStart ℓ, ℓ, ⟨hℓ, rfl⟩, rfl⟩
  exact (encard_le_encard h1).trans (encard_biUnion_le C.encard_start_le fun I _ =>
    C.encard_label_le ha hanti I)

/-! ### Lemmas 3.8 and 3.9 : multiplicity -/

/-- The paths `λTilde` and `γ λTilde'` intersect. -/
def Meets (γ : B.Mon) (ℓ ℓ' : C.Up) : Prop :=
  ∃ y ∈ C.udom ℓ, ∃ y' ∈ C.udom ℓ', C.uflow.pos (ℓ, y) = γ • C.uflow.pos (ℓ', y')

/-- Deck transformations preserve the area. -/
lemma measurePreserving_smul (σ : B.Mon) : MeasurePreserving (fun z : C.Sg => σ • z) C.AS C.AS := by
  refine ⟨C.smul_meas σ, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply (C.smul_meas σ) hS, C.area_eq _ (C.smul_meas σ hS), C.area_eq _ hS]
  refine lintegral_congr fun y => ?_
  congr 1
  rw [← (MulAction.injective σ).encard_image]
  congr 1
  ext z; constructor
  · rintro ⟨u, ⟨hu, hy⟩, rfl⟩
    exact ⟨hu, by rw [mem_preimage, C.G_smul]; exact hy⟩
  · rintro ⟨hz, hy⟩
    refine ⟨σ⁻¹ • z, ⟨by rw [mem_preimage, smul_inv_smul]; exact hz, ?_⟩, smul_inv_smul _ _⟩
    rw [mem_preimage, C.G_smul]; exact hy

/-- **Lemma 3.8.** -/
theorem exists_disjoint_buffers (γ : B.Mon) {B₁ B₂ B₃ B₄ : Set C.Up} (m₁ : MeasurableSet B₁)
    (m₂ : MeasurableSet B₂) (m₃ : MeasurableSet B₃) (m₄ : MeasurableSet B₄)
    (h₁ : C.μu B₁ = 10) (h₂ : C.μu B₂ = 10) (h₃ : C.μu B₃ = 10) (h₄ : C.μu B₄ = 10) :
    ∃ a ∈ B₁,
      ∃ b ∈ B₂,
        ∃ c ∈ B₃,
          ∃ d ∈ B₄, ¬C.Meets γ a c ∧ ¬C.Meets γ a d ∧ ¬C.Meets γ b c ∧ ¬C.Meets γ b d :=
  by
  have key :
    ∀ L L',
      MeasurableSet L →
        MeasurableSet L' →
          C.μu L = 10 →
            C.μu L' = 10 →
              C.μu.prod C.μu {z | z.1 ∈ L ∧ z.2 ∈ L' ∧ C.Meets γ z.1 z.2} ≤ 20 :=
    by
    intro L L' hL hL' h h'
    have e1 := C.grad_energy L hL
    have e2 := C.grad_energy L' hL'
    change _ ≤ _ * C.μu L at e1
    change _ ≤ _ * C.μu L' at e2
    rw [h] at e1; rw [h'] at e2
    have hκ : ENNReal.ofReal κ * 10 ≤ 20 := by
      calc
        _ ≤ ENNReal.ofReal 2 * 10 := by gcongr; linarith [B.κ_le]
        _ = 20 := by rw [ENNReal.ofReal_ofNat]; norm_num
    have hg' : Measurable fun x => C.grad L' (γ⁻¹ • x) :=
      (C.grad_meas L' hL').comp (C.smul_meas γ⁻¹)
    have e3 : ∫⁻ x, C.grad L' (γ⁻¹ • x) ^ 2 ∂C.AS = ∫⁻ x, C.grad L' x ^ 2 ∂C.AS :=
      (C.measurePreserving_smul γ⁻¹).lintegral_comp ((C.grad_meas L' hL').pow_const 2)
    have h4 := sq_lintegral_mul_le C.AS (C.grad_meas L hL) hg'
    rw [e3] at h4
    have h5 : (∫⁻ x, C.grad L x * C.grad L' (γ⁻¹ • x) ∂C.AS) ^ 2 ≤ 20 ^ 2 :=
      h4.trans ((mul_le_mul' (e1.trans hκ) (e2.trans hκ)).trans (by norm_num))
    exact
      (C.coarea L L' hL hL' γ).trans
        (le_of_not_gt fun hlt =>
          absurd h5 (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero hlt)))
  refine exists_disjoint_four C.μu (C.Meets γ) B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄ ?_
  rintro L (rfl | rfl) L' (rfl | rfl)
  · exact key _ _ m₁ m₃ h₁ h₃
  · exact key _ _ m₁ m₄ h₁ h₄
  · exact key _ _ m₂ m₃ h₂ h₃
  · exact key _ _ m₂ m₄ h₂ h₄

/-- `f` is flanked: it lies between two buffers of mass 10 of its bundle. -/
def Flanked (m : ℕ) (a : ℕ → ℝ) (f : C.Up) : Prop :=
  f ∈ C.LongU m a ∧ ∃ L₁ L₂ : Set C.Up,
    L₁ ⊆ {ℓ | ℓ ∈ C.LongU m a ∧ C.label m ℓ = C.label m f} ∧
    L₂ ⊆ {ℓ | ℓ ∈ C.LongU m a ∧ C.label m ℓ = C.label m f} ∧
    MeasurableSet L₁ ∧ MeasurableSet L₂ ∧ C.μu L₁ = 10 ∧ C.μu L₂ = 10 ∧
    (∀ g ∈ L₁, C.coord g < C.coord f) ∧ ∀ g ∈ L₂, C.coord f < C.coord g

/-- Index of the `k`-th terminal segment. -/
def term (k : ℕ) (ℓ : C.Up) : ℕ := hit (C.uvis ℓ) k - 1

lemma same_of_label {m : ℕ} {g f : C.Up} (h : C.label m g = C.label m f) :
    C.uvis g 0 = C.uvis f 0 ∧ ∀ j, 1 ≤ j → j ≤ m →
      C.uhit g j = C.uhit f j ∧ C.pcls j g = C.pcls j f ∧ C.lcls j g = C.lcls j f := by
  simp only [label, Prod.mk.injEq] at h
  refine ⟨h.1, fun j h1 hj => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact ⟨congrFun h.2.1 ⟨i, hj⟩, congrFun h.2.2.1 ⟨i, hj⟩, congrFun h.2.2.2 ⟨i, hj⟩⟩

/--
The comparison of two flanked paths in the proof of Lemma 3.9: the two terminal segments have the
same class up to orientation, and if the orientations agree the starting islands coincide after
translation. -/
theorem compare {m k : ℕ} {a : ℕ → ℝ} (hk : 1 ≤ k) (hkm : k ≤ m) {f f' : C.Up}
    (hf : C.Flanked m a f) (hf' : C.Flanked m a f') (γ : B.Mon)
    (hpt :
      ∃ y ∈ B.piece f.1 (C.term k f),
        ∃ y' ∈ B.piece f'.1 (C.term k f'), C.uflow.pos (f, y) = γ • C.uflow.pos (f', y')) :
    (C.useg f (C.term k f) = γ • C.useg f' (C.term k f') ∨
        C.useg f (C.term k f) = C.rev (γ • C.useg f' (C.term k f'))) ∧
      (C.useg f (C.term k f) = γ • C.useg f' (C.term k f') →
        C.uSrc (C.useg f 0) = γ • C.uSrc (C.useg f' 0)) :=
  by
  obtain ⟨hfl, L₁, L₂, s₁, s₂, m₁, m₂, u₁, u₂, c₁, c₂⟩ := hf
  obtain ⟨hfl', L₁', L₂', s₁', s₂', m₁', m₂', u₁', u₂', c₁', c₂'⟩ := hf'
  obtain ⟨g₁, hg₁, g₂, hg₂, g₁', hg₁', g₂', hg₂', n1, n2, n3, n4⟩ :=
    C.exists_disjoint_buffers γ m₁ m₂ m₁' m₂' u₁ u₂ u₁' u₂'
  have hsame : ∀ g ∈ ({ g₁, g₂ } : Set C.Up), g ∈ C.LongU m a ∧ C.label m g = C.label m f :=
    by rintro g (rfl | rfl); exacts [s₁ hg₁, s₂ hg₂]
  have hsame' :
    ∀ g ∈ ({ g₁', g₂' } : Set C.Up), g ∈ C.LongU m a ∧ C.label m g = C.label m f' := by
    rintro g (rfl | rfl); exacts [s₁' hg₁', s₂' hg₂']
  have hlong : ∀ g ∈ ({ f, g₁, g₂, f', g₁', g₂' } : Set C.Up), g.1 ∈ B.Long m a :=
    by
    rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hfl, (s₁ hg₁).1, (s₂ hg₂).1, hfl', (s₁' hg₁').1, (s₂' hg₂').1]
  obtain ⟨h1, h2⟩ :=
    C.crossing m a k γ f g₁ g₂ f' g₁' g₂' hk hkm hlong
      (fun g hg => C.joinsDistinct (hlong g hg) hkm)
      (by rintro g hg _ rfl; exact C.same_of_label (hsame g hg).2)
      (by rintro g hg _ rfl; exact C.same_of_label (hsame' g hg).2) (c₁ _ hg₁) (c₂ _ hg₂)
      (c₁' _ hg₁') (c₂' _ hg₂')
      (by rintro g (rfl | rfl) g' (rfl | rfl); exacts [n1, n2, n3, n4]) hpt
  refine ⟨h1, fun he => ?_⟩
  have hreach : ∀ {g : C.Up}, g ∈ C.LongU m a → ∀ j ≤ m, ∃ n, j + 1 ≤ #(met (C.uvis g) n) :=
    fun hg j hj => (C.reach_up hg).imp fun n hn => by omega
  have hret :
    ∀ {g : C.Up},
      g ∈ C.LongU m a → ∀ n, 1 ≤ n → n ≤ hit (C.uvis g) k → C.uvis g n ≠ C.uvis g 0 :=
    fun hg n h3 h4 =>
    C.no_return (hk.trans hkm) hg h3
      (h4.trans
        (hit_le ((show k + 1 ≤ m + 1 by omega).trans (le_card_hit (C.reach_up hg)))))
  have hinj := MulAction.injective (β := C.Isl) γ
  have hmapinj := Option.map_injective hinj
  have hstart : ∀ g ∈ ({ g₁, g₂ } : Set C.Up), C.uSrc (C.useg g 0) = C.uSrc (C.useg f 0) :=
    fun g hg => Option.some.inj (C.same_of_label (hsame g hg).2).1
  have hstart' :
    ∀ g ∈ ({ g₁', g₂' } : Set C.Up), C.uSrc (C.useg g 0) = C.uSrc (C.useg f' 0) :=
    fun g hg => Option.some.inj (C.same_of_label (hsame' g hg).2).1
  rcases h2 he with ⟨g', hg', ht⟩ | ⟨g, hg, ht⟩
  · have hl' := (hsame' g' hg').1
    have hl := (hsame g₁ (by simp)).1
    have :=
      start_eq_of_trace (v := fun n => (C.uvis g' n).map (γ • ·)) (R :=
        C.uSrc (C.useg g₁ 0)) (I := fun j => C.uhit g₁ j) (k := k)
        ((hreach hl' k hkm).imp fun n hn => by rw [card_met_map hinj]; exact hn) rfl
        (fun n h3 h4 h5 => by rw [hit_map hinj] at h4; exact hret hl' n h3 h4 (hmapinj h5))
        (fun j h3 h4 => hits_ne_start (hreach hl j (h4.trans hkm)) rfl h3)
        (fun i j h3 h4 h5 => hits_ne (hreach hl j (h5.trans hkm)) h4) ht
    have h6 : γ • C.uSrc (C.useg g' 0) = C.uSrc (C.useg g₁ 0) := Option.some.inj this
    rw [← hstart g₁ (by simp), ← h6, hstart' g' hg']
  · have hl := (hsame g hg).1
    have hl' := (hsame' g₁' (by simp)).1
    have :=
      start_eq_of_trace (v := C.uvis g) (R := γ • C.uSrc (C.useg g₁' 0)) (I := fun j =>
        (C.uhit g₁' j).map (γ • ·)) (k := k) (hreach hl k hkm) rfl
        (fun n h3 h4 => hret hl n h3 h4)
        (fun j h3 h4 =>
          by
          obtain ⟨h5, h6⟩ := hits_ne_start (hreach hl' j (h4.trans hkm)) rfl h3
          refine ⟨by simpa [uhit] using h5, fun h7 => h6 (hmapinj h7)⟩)
        (fun i j h3 h4 h5 h6 => hits_ne (hreach hl' j (h5.trans hkm)) h4 (hmapinj h6)) ht
    have h6 : C.uSrc (C.useg g 0) = γ • C.uSrc (C.useg g₁' 0) := Option.some.inj this
    rw [← hstart g hg, h6, hstart' g₁' (by simp)]

/--
**Lemma 3.9.** At most `2 d e` points of each fibre of `G` lie on `k`-th terminal segments of
flanked paths. -/
theorem multiplicity {m k : ℕ} {a : ℕ → ℝ} (hk : 1 ≤ k) (hkm : k ≤ m) (y : C.Us) :
    ({z | ∃ f, C.Flanked m a f ∧ ∃ t ∈ B.piece f.1 (C.term k f), C.uflow.pos (f, t) = z} ∩
          C.G ⁻¹' { y }).encard ≤
      (2 * (d * C.e) : ℕ) :=
  by
  set W :=
    {z | ∃ f, C.Flanked m a f ∧ ∃ t ∈ B.piece f.1 (C.term k f), C.uflow.pos (f, t) = z} ∩
      C.G ⁻¹' { y }
  rcases W.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0]; simp
  have hW :
    ∀ z ∈ W,
      ∃ (f : C.Up) (σ : B.Mon),
        C.Flanked m a f ∧
          (∃ t ∈ B.piece f.1 (C.term k f), C.uflow.pos (f, t) = z) ∧ σ • z = x :=
    by
    rintro z ⟨⟨f, hf, ht⟩, hz⟩
    obtain ⟨σ, hσ⟩ := C.G_trans z x (hz.trans (show C.G x = y from hx.2).symm)
    exact ⟨f, σ, hf, ht, hσ⟩
  have : Nonempty C.Up := ⟨(hW x hx).choose⟩
  choose! f σ hf ht hσ using hW
  let c : C.Sg → C.USeg := fun z => σ z • C.useg (f z) (C.term k (f z))
  let R : C.Sg → C.Isl := fun z => σ z • C.uSrc (C.useg (f z) 0)
  have hcmp :
    ∀ z ∈ W, ∀ z' ∈ W, (c z = c z' ∨ c z = C.rev (c z')) ∧ (c z = c z' → R z = R z') :=
    by
    intro z hz z' hz'
    obtain ⟨t, ht1, ht2⟩ := ht z hz
    obtain ⟨t', ht1', ht2'⟩ := ht z' hz'
    have :=
      C.compare hk hkm (hf z hz) (hf z' hz') ((σ z)⁻¹ * σ z')
        ⟨t, ht1, t', ht1', by rw [ht2, ht2', mul_smul, hσ z' hz', ← hσ z hz, inv_smul_smul]⟩
    obtain ⟨h1, h2⟩ := this
    refine ⟨h1.imp (fun h => ?_) (fun h => ?_), fun h => ?_⟩
    · simp only [c]; rw [h, mul_smul, smul_inv_smul]
    · simp only [c]; rw [h, C.smul_rev, mul_smul, smul_inv_smul]
    · have h3 :
        C.useg (f z) (C.term k (f z)) =
          ((σ z)⁻¹ * σ z') • C.useg (f z') (C.term k (f z')) :=
        by rw [mul_smul, eq_inv_smul_iff]; exact h
      simp only [R];
      rw [h2 h3, mul_smul, smul_inv_smul]
        -- one direction
  have hone : ∀ c₀, {z ∈ W | c z = c₀}.encard ≤ (d * C.e : ℕ) :=
    by
    intro c₀
    rcases {z ∈ W | c z = c₀}.eq_empty_or_nonempty with h | ⟨z₁, hz₁, hc₁⟩
    · rw [h]; simp
    refine le_trans ?_ (C.encard_deck_le (R z₁))
    refine Set.encard_le_encard_of_injOn (f := σ) ?_ ?_
    · rintro z ⟨hz, hc⟩
      have : R z₁ = R z := (hcmp z₁ hz₁ z hz).2 (hc₁.trans hc.symm)
      change C.IsStart ((σ z)⁻¹ • R z₁)
      rw [this, inv_smul_smul]; exact C.isStart _
    · rintro z ⟨hz, -⟩ z' ⟨hz', -⟩ h
      exact MulAction.injective (σ z) ((hσ z hz).trans (by rw [h]; exact (hσ z' hz').symm))
  have hsub : W ⊆ {z ∈ W | c z = c x} ∪ {z ∈ W | c z = C.rev (c x)} := fun z hz =>
    (hcmp z hz x hx).1.imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
  rw [two_mul, Nat.cast_add]
  exact add_le_add (hone _) (hone _)

end Cover

end MLC.Ct
