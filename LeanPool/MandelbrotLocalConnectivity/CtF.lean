/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtC
public import LeanPool.MandelbrotLocalConnectivity.TwA
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimA
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimC

/-!
# The frame of the count for a tower

`notes-review/AL-average.md`, section 3 (package "Count"), second part: STATEMENTS.
`MLC/Surface.lean` and `MLC/SurfaceTrimC.lean` to `MLC/SurfaceTrimI.lean` construct `Walks.Base`
for one map `F : ℂ → ℂ`
with `F⁻¹(K 1) = K 0`, for leaves that lie in `U_N ⊆ U` themselves. Here is what takes the place
of `Frame`, `Trim`, `SegData` for a tower `Tw.Tower p U C 𝐟 ι`, `N = T p`.

* `Full`: the lift of the leaf `ℓ` by `ι^N` is complete. **`CountGoal`: the aim of the package.**
* `CycS`, `Plane`: the tower in the coordinates of the disk. Each `𝐟 : U (k+1) → U k` becomes the
  restriction to the unit disk of a double cover `F k : ℂ → ℂ` with `(F k)⁻¹(𝔻) = 𝔻`, so that the
  topology
  of `MLC/Surface.lean` can be used for maps of the whole plane. `PlaneGoal`: this exists.
* `FrameS`: `Surf.Frame` for a sequence of maps; `K` depends on the level. There is NO field
  `F⁻¹(K 1) = K 0`, which is false for flowers. `Frame.toS`: a `Frame` is a `FrameS`.
* `Lifts`: the lifts of the leaves by `ι^N`, up to the height where they leave `U_N`.
* `CoversS`, `EscData`: the segments of the escaping lifts, as in `Surf.Covers`, `Surf.SegData`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S)

/-! ## 1. The aim -/

/--
The lift of the leaf `ℓ` by `ι^N` from its start is complete: it exists over all of `(0, 1)` and
ends at the copy of the end of `ℓ`.
-/
def Full {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {lw : ZMod p → ℝ}
    {Ce : ℝ} (is : ℕ → ℂ → ℂ) (N : ℕ) (D : Canon (U 0) (C 0) lw Ce) (ℓ : Fin D.m × ℝ) :
    Prop :=
  ∃ g : ℝ → ℂ,
    ContinuousOn g (Ioo 0 1) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, g y ∈ U N ∧ ft is 0 N (g y) = lp D.qh (ℓ, y)) ∧
        Tendsto g (𝓝[>] 0) (𝓝ˢ (C N (D.hs ℓ.1))) ∧ Tendsto g (𝓝[<] 1) (𝓝ˢ (C N (D.ht ℓ.1)))

/-- `𝐟` has a critical point in `C (k+1) 0`. (`Tw.Tower` alone allows maps of degree 1.) -/
def HasCrit {p : ℕ} (C : ℕ → ZMod p → Set ℂ) (fs : ℕ → ℂ → ℂ) : Prop :=
  ∀ k, ∃ c₀ ∈ C (k + 1) 0, deriv (fs k) c₀ = 0

/--
**The aim of the package**, (ii_avg) of `AL-average.md`: the leaves whose lift by `ι^{Tp}` is not
complete have mass at most `δ p K`. `W_i ≤ 2K` is the hypothesis on the local widths, `∑ XV ≤ K`
follows from the
bound for the outer width. All constants are chosen before `p`, `K` and the tower. -/
def CountGoal (Ce : ℝ) : Prop :=
  ∀ (T : ℕ) (δ : ℝ),
    0 < δ →
      ∃ A₀ : ℝ,
        0 < A₀ ∧
          ∀ (p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ),
            Tw.Tower p U C fs is →
              HasCrit C fs →
                ∀ (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ),
                  (∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) →
                    ∀ (D : Canon (U 0) (C 0) (fun i => 1 / h i) Ce),
                      Nonempty (D.Quads h P) →
                        ∀ K : ℝ,
                          A₀ ≤ p →
                            A₀ ≤ K →
                              (∀ i, 1 / h i ≤ 2 * K) →
                                ∑ a, D.XV a ≤ K →
                                  lm D.XH {ℓ | ℓ ∈ Lv D.XH ∧ ¬Full is (T * p) D ℓ} ≤
                                    ENNReal.ofReal (δ * (p * K))

/-! ## 2. The tower in the plane -/

/--
the continua at all levels; `K 0 i` are the islands of the base, `K n i` their copies at level `n`
-/
structure CycS {p : ℕ} (F : ℕ → ℂ → ℂ) (x : ℕ → ℂ) (K : ℕ → ZMod p → Set ℂ) : Prop where
  compact : ∀ k i, IsCompact (K k i)
  conn : ∀ k i, IsConnected (K k i)
  disj : ∀ k i j, i ≠ j → Disjoint (K k i) (K k j)
  crit : ∀ k, x k ∈ K (k + 1) 0
  onto : ∀ k i, F k '' K (k + 1) i = K k (i + 1)

/-- The tower in the coordinates `r k : U k → 𝔻`. -/
structure Plane {p : ℕ} (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ) (fs : ℕ → ℂ → ℂ)
    (F : ℕ → ℂ → ℂ) (x : ℕ → ℂ) (K : ℕ → ZMod p → Set ℂ) (r : ℕ → ℂ → ℂ) : Prop where
  dbl : ∀ k, Dbl (F k) (x k)
  cyc : CycS F x K
  hol : ∀ k, DifferentiableOn ℂ (r k) (U k)
  bij : ∀ k, BijOn (r k) (U k) (ball 0 1)
  img : ∀ k i, r k '' C k i = K k i
  comm : ∀ k, ∀ z ∈ U (k + 1), F k (r (k + 1) z) = r k (fs k z)
  pre : ∀ k, F k ⁻¹' ball 0 1 = ball 0 1

/--
`𝐟` in coordinates is a Blaschke product of degree 2, that is `A ∘ (z ↦ z²) ∘ B` with
automorphisms `A`, `B` of the disk; these extend to homeomorphisms of the plane.
-/
def PlaneGoal : Prop :=
  ∀ (p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ),
    Tw.Tower p U C fs is →
      HasCrit C fs →
        ∃ (F : ℕ → ℂ → ℂ) (x : ℕ → ℂ) (K : ℕ → ZMod p → Set ℂ) (r : ℕ → ℂ → ℂ),
          Plane U C fs F x K r

/-! ## 3. The frame -/

/-- the critical values of `F 0 ∘ ⋯ ∘ F (n-1)` -/
def CVS (F : ℕ → ℂ → ℂ) (x : ℕ → ℂ) (n : ℕ) : Set ℂ :=
  (fun k => ft F 0 (k + 1) (x k)) '' {k | k < n}

/-- `Surf.Frame` for a sequence of maps. -/
structure FrameS (F : ℕ → ℂ → ℂ) (x : ℕ → ℂ) {p : ℕ} (K : ℕ → ZMod p → Set ℂ) (n : ℕ) where
  dbl : ∀ k, Dbl (F k) (x k)
  cyc : CycS F x K
  /-- The homeomorphism giving the frame coordinates. -/
  Ψ : ℂ ≃ₜ ℂ
  /-- The centers of the separated squares in frame coordinates. -/
  a : ZMod p → ℂ
  /-- The positive size parameter of the squares. -/
  δ : ℝ
  δ_pos : 0 < δ
  sub : ∀ i, K 0 i ⊆ Ψ ⁻¹' Sq (a i) δ
  sep : ∀ i j, i ≠ j → 2 * δ ≤ |(a i).re - (a j).re|
  inj : InjOn re (Ψ '' CVS F x n)
  /-- The base point in the domain of frame coordinates. -/
  b : ℂ
  mem : b ∈ Om (Ψ '' CVS F x n)

namespace FrameS
variable {F : ℕ → ℂ → ℂ} {x : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} (R : FrameS F x K n)

/-- the disk `B_i` around `K 0 i` -/
def W (i : ZMod p) : Set ℂ := R.Ψ ⁻¹' Sq (R.a i) R.δ

/-- the components of the preimages of the disks -/
def Disk : Type :=
  { q : ZMod p × Set ℂ //
    ∃ z, ft F 0 n z ∈ R.W q.1 ∧ connectedComponentIn (ft F 0 n ⁻¹' R.W q.1) z = q.2 }

/-- the degree of `F 0 ∘ ⋯ ∘ F (n-1)` on a disk: the largest number of points in a fibre -/
def deg (Y : R.Disk) : ℕ := ⨆ w, (Y.val.2 ∩ ft F 0 n ⁻¹' {w}).ncard

/--
**The tower of components**, with "the component that contains `K n j`" in place of "`K_j` is a
component". The aim about the disks: they are topological disks, of degree at most `2 ^ T` for `n
= T p`.
-/
def DiskGoal : Prop :=
  ∀ T : ℕ, n = T * p → ∀ Y : R.Disk, Cell Y.val.2 ∧ R.deg Y ≤ 2 ^ T

variable (hn : (n : ZMod p) = 0)

lemma _root_.MLC.Ct.CycS.maps_ft (H : CycS F x K) (n : ℕ) :
    ∀ {i : ZMod p} {z : ℂ}, z ∈ K n i → ft F 0 n z ∈ K 0 (i + n) := by
  induction n with
  | zero => intro i z h; simpa using h
  | succ n ih =>
    intro i z h
    rw [ft_succ, zero_add]
    have h1 := ih (H.onto n i ▸ mem_image_of_mem (F n) h)
    rwa [add_assoc, add_comm (1 : ZMod p), ← Nat.cast_succ] at h1

include hn in
lemma prim_mem (i : ZMod p) {z : ℂ} (hz : z ∈ K n i) : ft F 0 n z ∈ R.W i := by
  have := R.cyc.maps_ft n hz
  rw [hn, add_zero] at this; exact R.sub i this

/-- the primary disk: the component that contains `K n i` -/
def prim (i : ZMod p) : R.Disk :=
  ⟨(i, connectedComponentIn (ft F 0 n ⁻¹' R.W i) (R.cyc.conn n i).nonempty.some), _,
    R.prim_mem hn i (R.cyc.conn n i).nonempty.some_mem, rfl⟩

lemma prim_sub (i : ZMod p) : K n i ⊆ (R.prim hn i).val.2 :=
  (R.cyc.conn n i).isPreconnected.subset_connectedComponentIn
    (R.cyc.conn n i).nonempty.some_mem fun _ hz => R.prim_mem hn i hz

end FrameS

/-! ## 4. The lifted leaves -/

section Lifts
variable {p : ℕ} [NeZero p] {U : Set ℂ} {K : ZMod p → Set ℂ} {lw : ZMod p → ℝ} {Ce : ℝ}

/-- **The lifts of the leaves of `D` by `φ : V → U`** (for `φ = ι^N`, `V = U_N`), from the copies
`K'` of the islands, up to the height `s ℓ` where the lift leaves `V`. Injectivity is not a field:
`φ (γ (ℓ, y))` is the
point of the leaf, so it determines `(ℓ, y)`. -/
structure Lifts (D : Canon U K lw Ce) (φ : ℂ → ℂ) (V : Set ℂ) (K' : ZMod p → Set ℂ) where
  /-- the height where the lift ends -/
  s : Fin D.m × ℝ → ℝ
  /-- the lift -/
  γ : (Fin D.m × ℝ) × ℝ → ℂ
  s_mem : ∀ ℓ ∈ Lv D.XH, s ℓ ∈ Ioc (0 : ℝ) 1
  dom : ∀ a, IsOpen {w ∈ Bx (D.XH a) | w.im < s (a, w.re)}
  hol : ∀ a, DifferentiableOn ℂ (fun w => γ ((a, w.re), w.im)) {w ∈ Bx (D.XH a) | w.im < s (a,
      w.re)}
  mem : ∀ ℓ ∈ Lv D.XH, ∀ y ∈ Ioo 0 (s ℓ), γ (ℓ, y) ∈ V
  lift : ∀ ℓ ∈ Lv D.XH, ∀ y ∈ Ioo 0 (s ℓ), φ (γ (ℓ, y)) = lp D.qh (ℓ, y)
  start : ∀ ℓ ∈ Lv D.XH, Tendsto (fun y => γ (ℓ, y)) (𝓝[>] 0) (𝓝ˢ (K' (D.hs ℓ.1)))
  /-- the lift is complete, or it leaves every compact set of `V` -/
  fin : ∀ ℓ ∈ Lv D.XH, (s ℓ = 1 ∧ Tendsto (fun y => γ (ℓ, y)) (𝓝[<] 1) (𝓝ˢ (K' (D.ht ℓ.1))))
      ∨ ∀ A ⊆ V, IsCompact A → ∀ᶠ y in 𝓝[<] s ℓ, γ (ℓ, y) ∉ A

/-- the escaping leaves -/
def Lifts.Esc {D : Canon U K lw Ce} {φ : ℂ → ℂ} {V : Set ℂ} {K' : ZMod p → Set ℂ}
    (Γ : Lifts D φ V K') : Set (Fin D.m × ℝ) :=
  {ℓ | ℓ ∈ Lv D.XH ∧ ∀ A ⊆ V, IsCompact A → ∀ᶠ y in 𝓝[<] Γ.s ℓ, Γ.γ (ℓ, y) ∉ A}

/--
The lifts exist for every immersion under which the islands correspond. No covering property of
`φ`, no inclusion `V ⊆ U` and no injectivity of `φ` is needed. The quadrilaterals are used for
`dom`: near its
start, a leaf is close to `K i` uniformly for the leaves next to it. -/
def LiftsGoal : Prop :=
  ∀ (p : ℕ) [NeZero p] (U V : Set ℂ) (K K' : ZMod p → Set ℂ) (lw : ZMod p → ℝ) (Ce : ℝ)
    (D : Canon U K lw Ce) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) (φ : ℂ → ℂ),
    Nonempty (D.Quads h P) →
      (∀ i, Height.AnnularCover U (⋃ j, K j) (K i) (h i) (P i)) →
        IsOpen U →
          IsOpen V →
            (∀ i, IsCompact (K i)) →
              (∀ i, IsCompact (K' i)) →
                (∀ i j, i ≠ j → Disjoint (K i) (K j)) →
                  Imm V K' U K φ → Nonempty (Lifts D φ V K')

end Lifts

/-! ## 5. The segments of the escaping lifts -/

section Seg
variable {F : ℕ → ℂ → ℂ} {x : ℕ → ℂ} {p : ℕ} [NeZero p] {K : ℕ → ZMod p → Set ℂ} {n : ℕ}
variable {U : Set ℂ} {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U (K 0) lw Ce} {φ : ℂ → ℂ} {V : Set ℂ}

/-- `z` is in the closed thin disk inside `Y` -/
def InDiskS (R : FrameS F x K n) (P : ZMod p → ℂ → ℂ) (t : ℝ) (Y : R.Disk) (z : ℂ) : Prop :=
  z ∈ Y.val.2 ∧ ft F 0 n z ∈ Vc (K 0) P t Y.val.1

/-- the annular covers at the disks `Y`; as `Surf.Covers` -/
structure CoversS (R : FrameS F x K n) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) (t₀ : ℝ) where
  /-- The covering maps for the lifted annuli at the frame disks. -/
  Q : R.Disk → ℂ → ℂ
  /-- The positive periods of the annular covering maps. -/
  k : R.Disk → ℕ
  cont : ∀ Y, ContinuousOn (Q Y) (S (h Y.val.1))
  g_Q : ∀ Y, ∀ z ∈ S (h Y.val.1), ft F 0 n (Q Y z) = P Y.val.1 z
  low :
    ∀ Y t,
      0 < t →
        t ≤ t₀ →
          Q Y '' S t = (Y.val.2 ∩ ft F 0 n ⁻¹' Vt (K 0) P t Y.val.1) \ ft F 0 n ⁻¹' ⋃ i, K 0 i
  k_pos : ∀ Y, 0 < k Y
  k_le : ∀ Y, k Y ≤ R.deg Y
  period : ∀ Y (m : ℤ), ∀ z ∈ S (h Y.val.1), Q Y (z + k Y * m) = Q Y z
  k_min : ∀ Y, ∀ z ∈ S t₀, ∀ w ∈ S t₀, Q Y z = Q Y w → ∃ m : ℤ, w = z + k Y * m

/-- `ψ` lifts `γ` over `J` to the annular cover at `Y` -/
structure LiftOnS (h : ZMod p → ℝ) {R : FrameS F x K n} (Q : R.Disk → ℂ → ℂ) (Y : R.Disk)
    (γ : ℝ → ℂ) (J : Set ℝ) (ψ : ℝ → ℂ) : Prop where
  cont : ContinuousOn ψ J
  mem : ∀ y ∈ J, ψ y ∈ S (h Y.val.1)
  eq : ∀ y ∈ J, Q Y (ψ y) = γ y

/--
**The segments of the escaping lifts**; compare `Surf.SegData`. The counted part of the lift `γ ℓ`
runs over `[a ℓ, s ℓ)`, where `a ℓ` is the LAST height at which the lift is in a closed primary
disk (of any index).
It is outside all primary disks after `a ℓ`, so `trim` holds. The last segment, `i + 1 = N ℓ`,
ends at `∂V`. The set `L` is all of `Esc` up to finitely many leaves (those through critical
values).
-/
structure EscData (R : FrameS F x K n) (hn : (n : ZMod p) = 0) (h : ZMod p → ℝ)
    (P : ZMod p → ℂ → ℂ) (Γ : Lifts D φ V (K n)) (t₀ η t : ℝ) extends CoversS R h P t₀ where
  /-- The measured set of escaping leaves used in the decomposition. -/
  L : Set (Fin D.m × ℝ)
  meas_L : MeasurableSet L
  L_sub : L ⊆ Γ.Esc
  null : lm D.XH (Γ.Esc \ L) = 0
  /-- the last height in a primary disk -/
  a : Fin D.m × ℝ → ℝ
  a_mem : ∀ ℓ ∈ L, a ℓ ∈ Ioo 0 (Γ.s ℓ)
  meas_a : Measurable a
  /-- the index of this primary disk -/
  start : Fin D.m × ℝ → ZMod p
  start_mem : ∀ ℓ ∈ L, InDiskS R P t (R.prim hn (start ℓ)) (Γ.γ (ℓ, a ℓ))
  avoid : ∀ ℓ ∈ L, ∀ y ∈ Ioo (a ℓ) (Γ.s ℓ), ∀ j, ¬InDiskS R P t (R.prim hn j) (Γ.γ (ℓ, y))
  off : ∀ ℓ ∈ L, ∀ y ∈ Ico (a ℓ) (Γ.s ℓ), ft F 0 n (Γ.γ (ℓ, y)) ∉ CVS F x n
  /-- number of non-trivial segments -/
  N : Fin D.m × ℝ → ℕ
  N_pos : ∀ ℓ ∈ L, 0 < N ℓ
  /-- the `i`-th non-trivial segment runs over `(c ℓ i, d ℓ i)` -/
  c : Fin D.m × ℝ → ℕ → ℝ
  /-- The terminal height of each segment of an escaping leaf. -/
  d : Fin D.m × ℝ → ℕ → ℝ
  c_zero : ∀ ℓ ∈ L, c ℓ 0 = a ℓ
  c_lt_d : ∀ ℓ ∈ L, ∀ i < N ℓ, c ℓ i < d ℓ i
  d_le_c : ∀ ℓ ∈ L, ∀ i, i + 1 < N ℓ → d ℓ i ≤ c ℓ (i + 1)
  /-- the last one escapes -/
  d_last : ∀ ℓ ∈ L, ∀ i, i + 1 = N ℓ → d ℓ i = Γ.s ℓ
  /-- the disk where the `i`-th segment starts; the segment before it ends there -/
  src : Fin D.m × ℝ → ℕ → R.Disk
  src_zero : ∀ ℓ ∈ L, src ℓ 0 = R.prim hn (start ℓ)
  src_mem : ∀ ℓ ∈ L, ∀ i < N ℓ, InDiskS R P t (src ℓ i) (Γ.γ (ℓ, c ℓ i))
  tgt_mem : ∀ ℓ ∈ L, ∀ i, i + 1 < N ℓ → InDiskS R P t (src ℓ (i + 1)) (Γ.γ (ℓ, d ℓ i))
  /-- segments run outside the closed thin disks -/
  free : ∀ ℓ ∈ L, ∀ i < N ℓ, ∀ y ∈ Ioo (c ℓ i) (d ℓ i), ∀ Y, ¬InDiskS R P t Y (Γ.γ (ℓ, y))
  /-- between two segments the path meets one disk only -/
  pass :
    ∀ ℓ ∈ L,
      ∀ i,
        i + 1 < N ℓ →
          ∀ y ∈ Icc (d ℓ i) (c ℓ (i + 1)),
            ∀ Y, InDiskS R P t Y (Γ.γ (ℓ, y)) → Y = src ℓ (i + 1)
  /-- and its excursions from this disk are trivial -/
  triv :
    ∀ ℓ ∈ L,
      ∀ i,
        i + 1 < N ℓ →
          ∀ u v,
            d ℓ i ≤ u →
              u < v →
                v ≤ c ℓ (i + 1) →
                  InDiskS R P t (src ℓ (i + 1)) (Γ.γ (ℓ, u)) →
                    InDiskS R P t (src ℓ (i + 1)) (Γ.γ (ℓ, v)) →
                      (∀ y ∈ Ioo u v, ∀ Y, ¬InDiskS R P t Y (Γ.γ (ℓ, y))) →
                        ∃ ψ,
                          LiftOnS h Q (src ℓ (i + 1)) (fun y => Γ.γ (ℓ, y)) (Icc u v) ψ ∧
                            (ψ u).im = t ∧ (ψ v).im = t
  /--
  an open interval of heights around the segment, and the lift of the segment to the annular cover
  at `src ℓ i`
  -/
  J : Fin D.m × ℝ → ℕ → Set ℝ
  J_open : ∀ ℓ i, IsOpen (J ℓ i)
  J_sub : ∀ ℓ ∈ L, ∀ i < N ℓ, Ico (c ℓ i) (d ℓ i) ⊆ J ℓ i ∧ J ℓ i ⊆ Ioo 0 (Γ.s ℓ)
  J_end : ∀ ℓ ∈ L, ∀ i, i + 1 < N ℓ → d ℓ i ∈ J ℓ i
  /-- The strip lifts of the segments of escaping leaves. -/
  lift : Fin D.m × ℝ → ℕ → ℝ → ℂ
  lift_on :
    ∀ ℓ ∈ L, ∀ i < N ℓ, LiftOnS h Q (src ℓ i) (fun y => Γ.γ (ℓ, y)) (J ℓ i) (lift ℓ i)
  lift_start : ∀ ℓ ∈ L, ∀ i < N ℓ, (lift ℓ i (c ℓ i)).im = t
  /-- a segment that ends at a disk is not trivial -/
  lift_end : ∀ ℓ ∈ L, ∀ i, i + 1 < N ℓ → h (src ℓ i).val.1 - η < (lift ℓ i (d ℓ i)).im
  /-- the last one goes to the upper end of the annular cover -/
  lift_last :
    ∀ ℓ ∈ L,
      ∀ i,
        i + 1 = N ℓ → Tendsto (fun y => (lift ℓ i y).im) (𝓝[<] Γ.s ℓ) (𝓝 (h (src ℓ i).val.1))

end Seg
end MLC.Ct
