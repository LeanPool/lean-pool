/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4SharpRoute
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW1A
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Bridge

/-!
# Tsk Rib Sharp

Kepler.Nli.TskCell3.TskRibSharp — 6-leaf `Flat56` True-Standard-Three closure of
`bank_TSKAJXYRIBCYXUsharp` (`nliTskRIBCYXUsharp`), retiring ALL 10 files in
`Kepler/Nli/Kernels/Gamma4/*` (bringing `Kepler/Nli/Kernels/` to 0 files!).

Route:
1. `Kepler.Text.bank_TSKAJXYRIBCYXUsharp_of_mono` (`Kepler/Text/Gamma4SharpRoute.lean`) reduces
   the bank to coordinatewise monotonicity of `gamma4fgcy · lmfun` on `[2, 2.001]^6`.
2. For each axis `k ∈ {0..5}`, a SINGLE `Flat56` `k2t` leaf (`by decide +kernel`) certifies
   `0 < restDerivTarget k cfgRibSharp` on `[2, 2.001]^6` (`min ∂ ≈ +0.082 > 0`).
3. `SharedW0.pin_axis_down_left` lifts `0 < restDerivTarget k` to coordinatewise monotonicity
   along each of the 6 axes.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.TskCell3

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ)
open Kepler.Nli.Engines.RestCompact
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CloseW1A (dX_box_pos_tsk tBox_del_of_tsk)


private noncomputable def cfgRibSharp : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 true true true true true true, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

private noncomputable def boxRibSharp : CBox6 :=
  ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨2001, 999⟩ ⟨2001, 999⟩ ⟨2001, 999⟩ ⟨2001, 999⟩ ⟨2001, 999⟩ ⟨2001, 999⟩⟩

private noncomputable def ribSharpSqrts : List QR :=
  [⟨353818621933, 31249999999⟩, ⟨11322195901857, 999999999999⟩,
   ⟨113136914771, 9999999999⟩, ⟨11330693943489, 999999999999⟩]

private theorem ribSharp_d0_ok :
    checkRestTreeAnalytic56 [.deriv 0 cfgRibSharp] [] [] .id boxRibSharp (.k2t 1365 ribSharpSqrts) =
      true := by
  decide +kernel

private theorem ribSharp_d1_ok :
    checkRestTreeAnalytic56 [.deriv 1 cfgRibSharp] [] [] .id boxRibSharp (.k2t 1365 ribSharpSqrts) =
      true := by
  decide +kernel

private theorem ribSharp_d2_ok :
    checkRestTreeAnalytic56 [.deriv 2 cfgRibSharp] [] [] .id boxRibSharp (.k2t 1365 ribSharpSqrts) =
      true := by
  decide +kernel

private theorem ribSharp_d3_ok :
    checkRestTreeAnalytic56 [.deriv 3 cfgRibSharp] [] [] .id boxRibSharp (.k2t 1365 ribSharpSqrts) =
      true := by
  decide +kernel

private theorem ribSharp_d4_ok :
    checkRestTreeAnalytic56 [.deriv 4 cfgRibSharp] [] [] .id boxRibSharp (.k2t 1365 ribSharpSqrts) =
      true := by
  decide +kernel

private theorem ribSharp_d5_ok :
    checkRestTreeAnalytic56 [.deriv 5 cfgRibSharp] [] [] .id boxRibSharp (.k2t 1365 ribSharpSqrts) =
      true := by
  decide +kernel

private theorem ribSharp_deriv_pos (k : Fin 6) (x : Fin 6 → ℝ)
    (hx : ∀ i : Fin 6, (2 : ℝ) ≤ x i ∧ x i ≤ 2.001) :
    0 < restDerivTarget k cfgRibSharp x := by
  have hok : checkRestTreeAnalytic56 [.deriv k cfgRibSharp] [] [] .id boxRibSharp (.k2t 1365
    ribSharpSqrts) = true := by
    fin_cases k
    · exact ribSharp_d0_ok
    · exact ribSharp_d1_ok
    · exact ribSharp_d2_ok
    · exact ribSharp_d3_ok
    · exact ribSharp_d4_ok
    · exact ribSharp_d5_ok
  have hmem : (tBox boxRibSharp).mem x := by
    intro i; have hxi := hx i
    fin_cases i <;>
      (simp only [tBox, boxRibSharp, vec6, qrToQ_toR] at hxi ⊢; norm_num at hxi ⊢;
        exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩)
  have hres := restDeriv_tree_sound_analytic k cfgRibSharp [] [] .id boxRibSharp (.k2t 1365
    ribSharpSqrts) hok
    (fun h => absurd rfl h)
    (tBox_pos_of_ge2 (fun i => by fin_cases i <;> simp [boxRibSharp, vec6, qrToQ_toR]))
    (tBox_del_of_tsk
      (by simp [boxRibSharp, vec6, qrToQ_toR])
      (by simp [boxRibSharp, vec6, qrToQ_toR]; norm_num)
      (fun i _ => by fin_cases i <;> simp [boxRibSharp, vec6, qrToQ_toR])
      (fun i _ => by fin_cases i <;> simp [boxRibSharp, vec6, qrToQ_toR] <;> norm_num))
    trivial x hmem (fun h => absurd rfl h)
  rcases hres with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hFp
  · cases hcg
  · cases ho

private theorem ribSharp_mono_axis (k : Fin 6) (x : Fin 6 → ℝ) (v : ℝ)
    (hx : ∀ i : Fin 6, (2 : ℝ) ≤ x i ∧ x i ≤ 2.001)
    (hvlo : x k ≤ v) (hvhi : v ≤ 2.001) :
    restGamma4F cfgRibSharp x ≤ restGamma4F cfgRibSharp (Function.update x k v) := by
  let b := Function.update x k v
  have hbox_z : ∀ z : Fin 6 → ℝ, (∀ i, x i ≤ z i ∧ z i ≤ b i) →
      ∀ i : Fin 6, (2 : ℝ) ≤ z i ∧ z i ≤ 2.001 := fun z hz i => by
    by_cases hik : i = k
    · subst hik; have := hz i; simp only [b, Function.update_self] at this
      exact ⟨le_trans (hx i).1 this.1, le_trans this.2 hvhi⟩
    · have := hz i; simp only [b, Function.update_of_ne hik] at this
      have heq : z i = x i := le_antisymm this.2 this.1
      rw [heq]; exact hx i
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpin := pin_axis_down_left k cfgRibSharp (G := fun _ => False) (a := x) (b := b)
    (c_const := -restGamma4F cfgRibSharp x + ε)
    (fun z hz i => by linarith [(hbox_z z hz i).1])
    (fun z hz => dX_box_pos_tsk
      (hbox_z z hz 0).1 (by linarith [(hbox_z z hz 0).2])
      (fun i _ => ⟨(hbox_z z hz i).1, by linarith [(hbox_z z hz i).2]⟩))
    (fun z hz i => by
      have hm : cfgRibSharp.lmMask i = true := by fin_cases i <;> rfl
      simp only [hm, ↓reduceIte]; linarith [(hbox_z z hz i).2, two_h0_eq])
    (fun _ _ _ h => by fin_cases k <;> cases h)
    (fun _ _ _ _ _ h => h)
    (fun z hz hzk => by
      left
      have heq : z = x := by
        funext i; by_cases hik : i = k
        · subst hik; exact hzk
        · have hzi := hz i
          simp only [b, Function.update_of_ne hik] at hzi
          exact le_antisymm hzi.2 hzi.1
      rw [heq]; linarith)
    (fun z hz _ => Or.inr (Or.inr (ribSharp_deriv_pos k z (hbox_z z hz))))
    b (fun i => by
      by_cases hik : i = k
      · subst hik; simp [b, hvlo]
      · simp [b, Function.update_of_ne hik])
  rcases hpin with hpos | hF
  · linarith
  · exact False.elim hF

private theorem cfgRibSharp_eq (x : Fin 6 → ℝ) :
    restGamma4F cfgRibSharp x = gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun := by
  unfold restGamma4F cfgRibSharp; simp

theorem nliTskRIBCYXUsharp : bank_TSKAJXYRIBCYXUsharp := by
  refine bank_TSKAJXYRIBCYXUsharp_of_mono ?_
  intro y1 y2 y3 y4 y5 y6 y1' y2' y3' y4' y5' y6' hb hb' h1 h2 h3 h4 h5 h6
  obtain ⟨b1l, b1h, b2l, b2h, b3l, b3h, b4l, b4h, b5l, b5h, b6l, b6h⟩ := hb
  obtain ⟨c1l, c1h, c2l, c2h, c3l, c3h, c4l, c4h, c5l, c5h, c6l, c6h⟩ := hb'
  let p0 := vec6 y1 y2 y3 y4 y5 y6
  let p1 := vec6 y1' y2 y3 y4 y5 y6
  let p2 := vec6 y1' y2' y3 y4 y5 y6
  let p3 := vec6 y1' y2' y3' y4 y5 y6
  let p4 := vec6 y1' y2' y3' y4' y5 y6
  let p5 := vec6 y1' y2' y3' y4' y5' y6
  let p6 := vec6 y1' y2' y3' y4' y5' y6'
  have s1 : restGamma4F cfgRibSharp p0 ≤ restGamma4F cfgRibSharp p1 := by
    have heq : Function.update p0 0 y1' = p1 := by funext i; fin_cases i <;> rfl
    rw [← heq]; exact ribSharp_mono_axis 0 p0 y1' (fun i => by
      fin_cases i <;> dsimp only [p0, vec6] <;> constructor <;> assumption) h1 c1h
  have s2 : restGamma4F cfgRibSharp p1 ≤ restGamma4F cfgRibSharp p2 := by
    have heq : Function.update p1 1 y2' = p2 := by funext i; fin_cases i <;> rfl
    rw [← heq]; exact ribSharp_mono_axis 1 p1 y2' (fun i => by
      fin_cases i <;> dsimp only [p1, vec6] <;> constructor <;> assumption) h2 c2h
  have s3 : restGamma4F cfgRibSharp p2 ≤ restGamma4F cfgRibSharp p3 := by
    have heq : Function.update p2 2 y3' = p3 := by funext i; fin_cases i <;> rfl
    rw [← heq]; exact ribSharp_mono_axis 2 p2 y3' (fun i => by
      fin_cases i <;> dsimp only [p2, vec6] <;> constructor <;> assumption) h3 c3h
  have s4 : restGamma4F cfgRibSharp p3 ≤ restGamma4F cfgRibSharp p4 := by
    have heq : Function.update p3 3 y4' = p4 := by funext i; fin_cases i <;> rfl
    rw [← heq]; exact ribSharp_mono_axis 3 p3 y4' (fun i => by
      fin_cases i <;> dsimp only [p3, vec6] <;> constructor <;> assumption) h4 c4h
  have s5 : restGamma4F cfgRibSharp p4 ≤ restGamma4F cfgRibSharp p5 := by
    have heq : Function.update p4 4 y5' = p5 := by funext i; fin_cases i <;> rfl
    rw [← heq]; exact ribSharp_mono_axis 4 p4 y5' (fun i => by
      fin_cases i <;> dsimp only [p4, vec6] <;> constructor <;> assumption) h5 c5h
  have s6 : restGamma4F cfgRibSharp p5 ≤ restGamma4F cfgRibSharp p6 := by
    have heq : Function.update p5 5 y6' = p6 := by funext i; fin_cases i <;> rfl
    rw [← heq]; exact ribSharp_mono_axis 5 p5 y6' (fun i => by
      fin_cases i <;> dsimp only [p5, vec6] <;> constructor <;> assumption) h6 c6h
  have hle := le_trans s1 (le_trans s2 (le_trans s3 (le_trans s4 (le_trans s5 s6))))
  simpa only [cfgRibSharp_eq, p0, p6, vec6] using hle

end Kepler.Nli.TskCell3
