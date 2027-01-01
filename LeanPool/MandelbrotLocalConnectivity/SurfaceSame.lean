/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceSameC
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimI

/-!
# The walk determines the time-`m` segments ([Jas26a, Section 3.3])

The field `same` of `AmpFinal.Align` for actual maps, with `Hor` and `walk` of the `Base` that
`exists_base'` constructs. [Jas26a, 3.3] says only: "Trivial segments can be pushed into their
disks, so for
any set of disks the class of `λ` in `U_N` with those disks filled, split at the other disks and
with trivial pieces omitted, is determined by the walk, the disks being simply connected."

* `MLC/SurfaceSameA.lean`: squares of paths, filled in strips and in cells; from squares to
  homotopies of proper paths.
* `MLC/SurfaceSameB.lean`: segments of the same class (`SegData.seg_sqr`) and passages through
  filled disks (`SegData.pass_push`).
* `MLC/SurfaceSameC.lean`: `Hole_Ct`, `SegData.run_hom` (any set of disks), `SegData.same_runs`
  (time `m`), `SegData.same_tseg` (in the model).

Only the direction "same class, hence homotopic" is proved and needed; not the converse. The only
hypothesis on topology is `Pseudo.DiskChart` (ACCEPTED).
-/

public section

open Set Function

noncomputable section
namespace MLC.Surf

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ}
variable [NeZero p] {R : Frame F x₀ K (8 * p)} {U : Set ℂ} {h : ZMod p → ℝ}
  {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

/--
**`AmpFinal.Align.same` for the `Base` of an actual map.** `hDC`, `hS`, `hBJ`: ACCEPTED, see their
definitions. `X` and `Ln` are the marking of `U_N \ A_m` and the landing of paths in the model;
for a
marked map they are proved (`AlignM.Mk.idn`, `AlignM.lands`). -/
theorem same_base {hn : ((8 * p : ℕ) : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ}
    (Z : SegData R hn E t₀ η t) (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
    (Tu : Tuned E t₀ η) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hdet : ∀ w ∈ F^[8 * p] ⁻¹' U, 0 ≤ (fderiv ℝ F^[8 * p] w).det) {κ w Wout : ℝ}
    (hd : Height.DilLE F U (8 * p) κ) (hκ : 1 ≤ κ) (hκ' : κ ≤ 1.05) (hw : 0 < w)
    (h1 : ∀ i, lw i ≤ κ * w) (h2 : ∀ i, w / (2 * κ) ≤ lw i) (hv : ∑ a, D.XV a ≤ Wout)
    (hDC : Pseudo.DiskChart) (hS : Annul.Schoenflies) (hBJ : AlignM.BasinJordan) {a : ℂ}
    (φ : Set ℂ → ℂ → ℂ) (Mo : Height.Model a p) {hh : ℕ → ℂ → ℂ} {kk : ℕ → ℂ → ℂ}
    (X :
      ∀ m ≤ 8 * p,
        AlignM.Ident (hh m) (kk m) (AlignM.DT a p m) (Tn F K m) (F^[8 * p] ⁻¹' U))
    (Ln : ∀ m, AlignM.Lands (AlignM.DT a p m)) :
    let B : Walks.Base p κ w Wout Cerr :=
      (Z.trimmed T H Tu hF hdet).base hF hd hκ hκ' hw h1 h2 hv
    ∀ m ≤ 8 * p,
      ∀ ℓ ℓ' : B.Leaf,
        AmpFinal.Hor B ℓ →
          B.walk ℓ' = B.walk ℓ →
            AlignActual.tlen Z m ℓ'.val = AlignActual.tlen Z m ℓ.val ∧
              ∀ j < AlignActual.tlen Z m ℓ.val,
                AmpFinal.Hom ((AlignM.sys hS hBJ a p φ Mo).Fl m)
                  (AlignActual.tseg Z a kk m ℓ'.val j) (AlignActual.tseg Z a kk m ℓ.val j) :=
  by
  intro B m hm ℓ ℓ' hor hwalk
  have hL : ℓ.val ∈ Z.L := ℓ.property
  have hL' : ℓ'.val ∈ Z.L := ℓ'.property
  have hN := Z.N_pos ℓ.val hL
  have h3 : (Z.tgt ℓ.val (Z.N ℓ.val - 1)).isSome :=
    by
    obtain ⟨i, hi⟩ := hor
    have h4 : Z.sTgt (Z.cls ℓ.val (Z.N ℓ.val - 1)) = some (R.prim (by simp) i) := hi
    rw [Z.sTgt_cls T H hL (by omega)] at h4; rw [h4]; rfl
  exact Z.same_tseg T H hDC hS hBJ φ Mo hL hL' hwalk h3 hm (X m hm) (Ln m)

end MLC.Surf
