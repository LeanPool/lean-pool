/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignActualA
public import LeanPool.MandelbrotLocalConnectivity.AmpFinal
public import LeanPool.MandelbrotLocalConnectivity.SurfaceSame

/-!
# `AmpFinal.Align` for actual maps, from the parts ([Jas26a, Sections 3.3, 4])

`Act hS hBJ Cerr Full`: all data of an actual planar pair that the construction uses: the frame
`R`, the canonical diagram `D` with its quadrilaterals `E`, the
segment data `Z` with the scales, the superstable model `a` with its marking `Mk` and the marks of
the canonical arcs. `Act.B` is the `Walks.Base` of
`Surf.Trimmed.base` for `Z.trimmed`, `Act.M` the model `AlignM.sys`.

`Act.align` builds `Align X.B`. Constructed here: `M`, `K` (`AlignM.kahn`), the marks
(`AlignM.ArcMarks`), `arc`, `arc_or`, `tlen`, `tseg`, `tpiece`
(`MLC/AlignActualA.lean`) with `tpiece_meas`, `tpiece_sub`, `tpiece_disj`, `tseg_arc` (from
`AlignM.harc` and `Surf.run_path`), and `same`
(`Surf.same_base`, `MLC/SurfaceSame.lean`). The other fields are the hypotheses `CutH`, `Whole0`,
`WholePos`, `WeightH` (with the labels given
there), and `tseg_arc` uses `InjH` (the prolonged paths are embedded).
-/

@[expose] public section

open Set Filter Topology Complex Metric unitInterval
open scoped ENNReal

noncomputable section
namespace MLC.AlignActual
open MLC.Surf MLC.AmpFinal

/-- A property of canonical diagrams with their quadrilaterals. -/
def CanonPred (Cerr : ℝ) : Type :=
  ∀ (U : Set ℂ) (p : ℕ) [NeZero p] (K : ZMod p → Set ℂ) (h : ZMod p → ℝ)
    (P : ZMod p → ℂ → ℂ) (D : Canon U K (fun i => 1 / h i) Cerr), D.Quads h P → Prop

/--
**All data of an actual planar pair that the construction of `Align` uses**, with the hypotheses
of `Height.Amplification` and everything
the construction produced on the way. The parameter `Full` is the completeness of the list of
canonical arcs (ACCEPTED and PREPRINT, as
`Surf.CanonicalQuads`; its exact form is fixed with `MLC/CanonA.lean`). -/
structure Act (hS : Annul.Schoenflies) (hBJ : AlignM.BasinJordan) (Cerr : ℝ)
    (Full : CanonPred Cerr) where
  /-- The dynamical map of the planar pair. -/
  F : ℂ → ℂ
  /-- The target domain of the planar pair. -/
  U : Set ℂ
  /-- The distinguished critical point of the planar pair. -/
  x₀ : ℂ
  /-- The period of the primitive cycle. -/
  p : ℕ
  inst : NeZero p
  two_le : 2 ≤ p
  /-- The compact sets of the primitive cycle, indexed in dynamical order. -/
  K : ℕ → Set ℂ
  /-- The heights of the annular covers at the ends of the cycle. -/
  h : ℕ → ℝ
  /-- The projection maps of the annular covers. -/
  P : ℕ → ℂ → ℂ
  /-- The upper bound on the distortion of the return map. -/
  κ : ℝ
  /-- The reference reciprocal height used to compare the annular covers. -/
  w : ℝ
  /-- The outer width bound, reciprocal to the modulus bound. -/
  Wout : ℝ
  /-- the hypotheses of `Height.Amplification` -/
  pp : Height.PlanarPair F U x₀
  pc : Height.PrimitiveCycle F U x₀ p K
  hol : ∀ z ∈ Height.cyc p K, ∀ᶠ z' in 𝓝 z, DifferentiableAt ℂ F z'
  /-- The positive lower bound on the outer modulus. -/
  μ : ℝ
  hμ : 0 < μ
  hA : Funnel.ModGE U (Height.cyc p K) μ
  eW : Wout = 1 / μ
  /-- the annular covers at the ends -/
  fun_ : Funnel.Funnels F (F ⁻¹' U) U p K h P
  cov : ∀ i < p, Height.AnnularCover U (Height.cyc p K) (K i) (h i) (P i)
  hn : ((8 * p : ℕ) : ZMod p) = 0
  /-- The frame for the return map of order `8 * p`. -/
  R : Frame F x₀ (KK K p) (8 * p)
  /-- the neighborhoods of the frame lie in `U` -/
  hRU : ∀ i, R.W i ⊆ U
  /-- The canonical arc system with weights given by reciprocal heights. -/
  D : Canon U (KK K p) (fun i => 1 / h i.val) Cerr
  /-- The canonical quadrilaterals associated with the given covers. -/
  E : D.Quads (fun i => h i.val) (fun i => P i.val)
  ess : AlignM.Essential D
  full : Full U p (KK K p) (fun i => h i.val) (fun i => P i.val) D E
  /-- The initial height parameter for the segments. -/
  t₀ : ℝ
  /-- The margin parameter for the segment construction. -/
  η : ℝ
  /-- The size parameter for the small disks in the construction. -/
  τ : ℝ
  /-- The segment data in the frame and canonical quadrilaterals. -/
  Z : SegData R hn E t₀ η τ
  T : Strips R U (fun i => h i.val) (fun i => P i.val)
  H : Fine R hn U (fun i => h i.val) (fun i => P i.val) t₀ η τ
  /-- the disks are thin compared with the annular covers (for the smoothing in `test`) -/
  small : ∀ i < p, 50 * τ ≤ h i
  Tu : Tuned E t₀ η
  hF : ContDiff ℝ (⊤ : ℕ∞) F
  hdet : ∀ z ∈ F^[8 * p] ⁻¹' U, 0 ≤ (fderiv ℝ F^[8 * p] z).det
  hd : Height.DilLE F U (8 * p) κ
  hκ : 1 ≤ κ
  hκ' : κ ≤ 1.05
  hw : 0 < w
  h1 : ∀ i : ZMod p, 1 / h i.val ≤ κ * w
  h2 : ∀ i : ZMod p, w / (2 * κ) ≤ 1 / h i.val
  hv : ∑ b, D.XV b ≤ Wout
  /-- the superstable model -/
  a : ℂ
  Mo : Height.Model a p
  marked : Height.Marked a F U p K (8 * p)
  /-- The coordinate maps of the primitive model. -/
  φ : Set ℂ → ℂ → ℂ
  hP : Prim.Model a p φ
  /-- the marking of Theorem 2.5 and Lemma 2.6 -/
  mh : ℂ → ℂ
  /-- The inverse marking used on the model arcs. -/
  mkk : ℂ → ℂ
  /-- The first family of maps in the marking. -/
  hh : ℕ → ℕ → ℂ → ℂ
  /-- The second family of maps in the marking. -/
  kk : ℕ → ℕ → ℂ → ℂ
  /-- The family of marking homotopies. -/
  Tm : ℕ → ℕ → ℝ × ℂ → ℂ
  hmk : AlignM.Mk a p F U (KK K p) (8 * p) mh mkk hh kk Tm
  /-- the neighborhoods and coordinates of the marking -/
  sV : ZMod p → Set ℂ
  /-- The marked neighborhoods on the return-map side. -/
  sW : ZMod p → Set ℂ
  /-- The first family of model-side coordinates. -/
  sφ : ZMod p → ℂ → ℂ
  /-- The second family of model-side coordinates. -/
  sΘ : ZMod p → ℂ → ℂ
  /-- The first family of return-map-side coordinates. -/
  sφ' : ZMod p → ℂ → ℂ
  /-- The second family of return-map-side coordinates. -/
  sΘ' : ZMod p → ℂ → ℂ
  sides : AlignM.Sides a p F x₀ U (KK K p) (8 * p) sV sW sφ sΘ sφ' sΘ'
  /-- the marks of the canonical arcs -/
  x : Fin D.m → C(I, ℂ)
  hx : @AlignM.ArcMarks hS hBJ a p inst φ Mo U (KK K p) _ _ D mkk x

namespace Act
variable {hS : Annul.Schoenflies} {hBJ : AlignM.BasinJordan} {Cerr : ℝ}
  {Full : CanonPred Cerr} (X : Act hS hBJ Cerr Full)

instance : NeZero X.p := X.inst

/-- the trimmed lifts -/
def W : Trimmed X.R X.D := X.Z.trimmed X.T X.H X.Tu X.hF X.hdet

/-- **the `Base`** -/
def B : Walks.Base X.p X.κ X.w X.Wout Cerr := X.W.base X.hF X.hd X.hκ X.hκ' X.hw X.h1 X.h2 X.hv

/-- **the superstable model** -/
def M : Sys X.p := AlignM.sys hS hBJ X.a X.p X.φ X.Mo

/-- the number of non-trivial time-`t` segments -/
def tl (t : ℕ) (ℓ : X.B.Leaf) : ℕ := tlen X.Z t ℓ.val

/-- the `n`-th non-trivial time-`t` segment, in the model -/
def ts (t : ℕ) (ℓ : X.B.Leaf) (n : ℕ) : C(I, X.M.S) := tseg X.Z X.a (X.kk (8 * X.p)) t ℓ.val n

/-- its heights -/
def tp (t : ℕ) (ℓ : X.B.Leaf) (n : ℕ) : Set ℝ := tpiece X.Z t ℓ.val n

/-- the mark of an arc -/
def mark (α : X.B.Arc) : C(I, X.M.S) := AlignM.mk X.x α

/-- the arc of a leaf -/
def arc (ℓ : X.B.Leaf) : X.B.Arc := (ℓ.val.1, true)


/-! ## The hypotheses: the parts that other files prove -/

/-- The prolonged paths are embedded. To be proved here. -/
def InjH : Prop :=
  ∀ t ≤ 8 * X.p,
    ∀ ℓ : X.B.Leaf, Hor X.B ℓ → ∀ r ∈ nruns X.Z t ℓ.val, InjOn (run X.Z ℓ.val r.1 r.2) (Ioo 0 1)

/--
The field `cut`. NEW, PROVED where used (`AlignCut.cutH`; first half of the proof of Lemma 4.1);
`MLC/AlignCut*.lean` (`accd29b93e9656d19`).
-/
def CutH : Prop :=
  ∀ t < 8 * X.p,
    ∀ ℓ,
      Hor X.B ℓ →
        ∀ n < X.tl t ℓ,
          ∃ L b,
            (∀ a ∈ L, ∃ i < X.tl (t + 1) ℓ, a = X.ts (t + 1) ℓ i) ∧
              Conc (X.M.Dl (t + 1) \ X.M.Dl t) L b ∧ Hom (X.M.Fl t) b (X.ts t ℓ n)

/--
The field `whole` for `t > 0`. NEW, PROVED where used (`AlignCut.wholePos`; Section 3.3, end);
`MLC/AlignCut*.lean` (`accd29b93e9656d19`).
-/
def WholePos : Prop :=
  ∀ t,
    0 < t →
      t ≤ 8 * X.p →
        ∀ ℓ,
          Hor X.B ℓ →
            ∃ b,
              Conc (X.M.Dl t \ X.M.Dl 0) ((List.range (X.tl t ℓ)).map (X.ts t ℓ)) b ∧
                Hom (X.M.Fl 0) b (X.mark (X.arc ℓ))

/--
The field `whole` at `t = 0`: the trimmed lift is one time-`0` segment, and it represents the arc
of its leaf. NEW (Section 3.2), PROVED where used (`AlignActual.Act.whole0_of`).
-/
def Whole0 : Prop :=
  ∀ ℓ, Hor X.B ℓ → X.tl 0 ℓ = 1 ∧ Hom (X.M.Fl 0) (X.ts 0 ℓ 0) (X.mark (X.arc ℓ))

/--
The fields `W`, `W_nonneg`, `test`, `proj`. ACCEPTED (textbook) and NEW, see `AmpFinal.Align`;
`MLC/AlignWeight*.lean` (`a90feb85e1600bd35`).
PROVED where used (`AlignActual.Act.weightH_of_segQ`); the labels give the origin. -/
def WeightH : Prop :=
  ∃ W : ℕ → X.B.Leaf → ℕ → ℝ,
    (∀ t ℓ n, 0 ≤ W t ℓ n) ∧
      (∀ t ≤ 8 * X.p,
          ∀ ℓ,
            Hor X.B ℓ →
              ∀ n < X.tl t ℓ,
                ∀ ε : ℝ,
                  0 < ε →
                    ∃ ρ : X.B.UN → ℝ≥0∞,
                      Measurable ρ ∧
                        ∫⁻ y, ρ y ^ 2 ∂X.B.AN ≤ ENNReal.ofReal (1.1 * (W t ℓ n + 2) + ε) ∧
                          ∀ ℓ' n',
                            Hor X.B ℓ' →
                              n' < X.tl t ℓ' →
                                HomU (X.M.Fl t) (X.ts t ℓ' n') (X.ts t ℓ n) →
                                  1 ≤ X.B.flow.len ρ ℓ' (X.tp t ℓ' n')) ∧
        (∀ t ≤ 8 * X.p,
          ∀ ℓ,
            Hor X.B ℓ →
              ∀ n < X.tl t ℓ,
                0 < W t ℓ n →
                  ∃ a a' : ℝ,
                    W t ℓ n + 2 = max a 2 ∧
                      a ≤ X.κ * a' ∧
                        ((∃ α,
                            Hom (X.M.Fl 0) ((X.M.it t).comp (X.ts t ℓ n)) (X.mark α) ∧
                              max a' 2 ≤ X.B.X α + 2) ∨
                          max a' 2 ≤ 0 + 2))

/-! ## `tseg_arc` and `same` -/

lemma rep_spec {k : ℂ → ℂ} {A : Set ℂ} {γ : ℝ → ℂ} (h : ∃ x, AlignM.Rd k A γ x) :
    AlignM.Rd k A γ (rep k A γ) := by
  classical
  rw [rep, dite_eq_left_of_eq_true (eq_true h)];
  exact h.choose_spec

lemma hor_some {ℓ : X.B.Leaf} (hor : Hor X.B ℓ) : (X.Z.tgt ℓ.val (X.Z.N ℓ.val - 1)).isSome := by
  have hN := X.Z.N_pos ℓ.val ℓ.property
  obtain ⟨i, hi⟩ := hor
  have h4 : X.Z.sTgt (X.Z.cls ℓ.val (X.Z.N ℓ.val - 1)) = some (X.R.prim (by simp) i) := hi
  rw [X.Z.sTgt_cls X.T X.H ℓ.property (by omega)] at h4; rw [h4]; rfl

lemma lands (t : ℕ) : AlignM.Lands (AlignM.DT X.a X.p t) :=
  AlignM.lands hS hBJ X.Mo
    (AlignM.cyc_model X.Mo fun i hi => (hBJ X.a X.p (NeZero.pos X.p) X.Mo i hi).1) t

theorem tseg_arc (hDC : Pseudo.DiskChart) (hI : X.InjH) :
    ∀ t ≤ 8 * X.p, ∀ ℓ, Hor X.B ℓ → ∀ n < X.tl t ℓ, X.M.HArc t (X.ts t ℓ n) :=
  by
  intro t ht ℓ hℓ j hj
  have hm := nrun_mem X.Z hj
  obtain ⟨h1, h2⟩ := X.Z.run_path X.T X.H hDC ℓ.property (X.hor_some hℓ) ht (nrun_runs X.Z hj)
  have Y := X.hmk.idn (8 * X.p) le_rfl t ht
  exact
    AlignM.harc hS hBJ X.φ X.Mo Y h1 h2 (hI t ht ℓ hℓ _ hm) (nrun_not_triv X.Z hj)
      (rep_spec (AlignM.Rd.exists_ Y (X.lands t) h1 h2))

theorem same (hDC : Pseudo.DiskChart) :
    ∀ t ≤ 8 * X.p,
      ∀ ℓ ℓ',
        Hor X.B ℓ →
          X.B.walk ℓ' = X.B.walk ℓ →
            X.tl t ℓ' = X.tl t ℓ ∧
              ∀ n < X.tl t ℓ, Hom (X.M.Fl t) (X.ts t ℓ' n) (X.ts t ℓ n) :=
  same_base X.Z X.T X.H X.Tu X.hF X.hdet X.hd X.hκ X.hκ' X.hw X.h1 X.h2 X.hv hDC hS hBJ X.φ
    X.Mo (fun m hm => X.hmk.idn (8 * X.p) le_rfl m hm) X.lands

/-! ## `Align` -/

/-- **`Align` for actual maps**, from the parts. -/
def align (hDC : Pseudo.DiskChart) (hI : X.InjH) (hC : X.CutH) (hW0 : X.Whole0)
    (hWP : X.WholePos) (hWt : X.WeightH) (hO : AlignM.OuterArc)
    (hK : AlignM.KahnFact hS hBJ) : Align X.B
    where
  M := X.M
  K := AlignM.kahn hS hBJ X.Mo X.φ X.two_le X.hP hO hK
  rev_ne := X.hx.rev_ne
  mark := X.mark
  mark_arc := X.hx.mark_arc
  mark_src := X.hx.mark_src
  mark_rev := X.hx.mark_rev
  mark_disj := X.hx.mark_disj
  arc := X.arc
  arc_or ℓ ℓ' := by simp [Act.arc, Act.B, Trimmed.base, Canon.arcs]
  tlen := X.tl
  tseg := X.ts
  tpiece := X.tp
  tpiece_meas t ℓ n := by unfold Act.tp tpiece; split_ifs <;> measurability
  tpiece_sub t ℓ n := tpiece_sub' X.Z ℓ.property n
  tpiece_disj t ℓ n n' hn hn' hne := tpiece_disj' X.Z ℓ.property hn hn' hne
  tseg_arc := X.tseg_arc hDC hI
  same := X.same hDC
  cut := hC
  whole t ht ℓ
    hℓ := by
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · obtain ⟨e1, e2⟩ := hW0 ℓ hℓ
      refine ⟨X.ts 0 ℓ 0, ?_, e2⟩
      rw [e1]; exact Conc.single _
    · exact hWP t ht0 ht ℓ hℓ
  W := hWt.choose
  W_nonneg := hWt.choose_spec.1
  test := hWt.choose_spec.2.1
  proj := hWt.choose_spec.2.2

end Act
end MLC.AlignActual
