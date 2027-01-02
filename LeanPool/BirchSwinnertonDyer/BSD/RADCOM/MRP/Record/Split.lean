/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Record.Close
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Record.Toll
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.NoTwo
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Record.Core
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Record.Laws
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Projector
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.OrbitSign
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.GradeFlag

/-!
# Split estimate

If the layers have a cheap divider then grading records satisfies
our estimates. The layer splitting supplies core representatives for
a sector-compatible grid. The masks act on these core representatives
by signs depending only on the record. The sign bounds force small
movement under grading.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
variable {C : Sheet} {J : Type}

namespace MRP
namespace Divider
open Arr

/-! Record code. -/

open scoped Classical in
/-- The `k`-th bit encoding a value in `Fin 3`: `0` gives `1`, `1` gives the flag `k`, `2` gives
`0`. -/
def bit (b : Fin 3) (k : Bool) : ZMod 2 :=
  if b = 0 then 1 else if b = 1 ∧ k then 1 else 0

open scoped Classical in
/-- The bit of the left or right record entry at position `i`. -/
def digit (r : Record J) (k s : Bool) (i : J) : ZMod 2 :=
  bit (if s then r.r i else r.l i) k

open scoped Classical in
/-- The binary code of a record indexed by bit, side and position. -/
def code (r : Record J) (x : Bool × Bool × J) : ZMod 2 :=
  digit r x.1 x.2.1 x.2.2

open scoped Classical in
theorem code_injective : Function.Injective (code (J := J)) := by
  have h : ∀ a b, (∀ k, bit a k = bit b k) → a = b := by decide
  intro r q e
  exact Record.ext (funext fun i => h _ _ fun k => congrFun e (k,false,i))
    (funext fun i => h _ _ fun k => congrFun e (k,true,i))

open scoped Classical in
/-- The `ZMod 2` inner product of the mask `u` with the digits of the record. -/
def parity [Fintype J] (k s : Bool) (u : J → ZMod 2) (r : Record J) : ZMod 2 :=
  ∑ i, u i * digit r k s i

open scoped Classical in
theorem parity_eq [Fintype J] (k s : Bool) (u : J → ZMod 2)
    {r : Record J} {π : Equiv.Perm J} (hr : r.Fits π) :
    parity k s u r = ∑ i, u (side s i (π i)) * bit (r.l i) k := by
  cases s
  · rfl
  · symm
    exact Fintype.sum_equiv π _ _ (fun i => by rw [hr i]; rfl)

/-! Pair layer cores. -/

variable [C.Tensor] {t : Test C J} (a : Divider t) (ht : t.Valid)

open scoped Classical in
/-- The pair cut for value `b`: `K`, `T` intersected with the kernel of `p`, or the kernel of `q`.
-/
def kernel (i j : J) (b : Fin 3) : C.Cut :=
  if b = 0 then t.K i j
  else if b = 1 then t.T i j ⊓ (a.p i j).ker
  else (a.q i j).ker

open scoped Classical in
theorem disjoint (i j b) : Disjoint (t.lo i j b) (a.kernel i j b) := by
  rw [Test.lo, kernel, ← (a.proj_p i j).im, ← (a.proj_q i j).im]
  split
  · exact disjoint_bot_left
  split
  · exact (a.proj_p i j).toProj.disjoint.mono_right inf_le_right
  · exact (a.proj_q i j).toProj.disjoint

include ht

open scoped Classical in
theorem span (i j b) : t.lo i j b ⊔ a.kernel i j b = t.hi i j b := by
  rw [Test.lo, Test.hi, kernel]
  split
  · rw [bot_sup_eq]
  split
  · rw [inf_comm, ← sup_inf_assoc_of_le _ (ht.K_le i j),
      ← (a.proj_p i j).im, (a.proj_p i j).toProj.sup]
    exact inf_of_le_right (ht.T_le i j)
  · rw [← (a.proj_q i j).im, (a.proj_q i j).toProj.sup]
    rfl

open scoped Classical in
theorem kernel_le (i j b) : a.kernel i j b ≤ t.pack.full i j :=
  le_sup_right.trans ((a.span ht i j b).le.trans (ht.hi_le ..))

open scoped Classical in
theorem component (i j b k) :
    a.kernel i j b ≤
      if bit b k = 0 then (a.pr k i j).ker else (a.pr k i j).im := by
  have hp := a.proj_p i j
  have hq := a.proj_q i j
  rcases (show ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2 by decide) b with rfl|rfl|rfl <;> cases k
  · exact hp.im.ge
  · exact (ht.K_le i j).trans hq.im.ge
  · exact inf_le_right
  · exact inf_le_left.trans hq.im.ge
  · exact (hq.toProj.eq_comp_iff hp.src).mp (a.chain i j)
  · exact le_rfl

open scoped Classical in
theorem mask_eigen (k s u i j b) :
    (a.mask k s u i j).EigenSign (a.kernel i j b) (u (side s i j) * bit b k) := by
  rw [mask]
  split
  next h =>
    rw [show u (side s i j) = 1 from (show ∀ v : ZMod 2, v ≠ 0 → v = 1 by decide) _ h, one_mul]
    intro x hx
    have hx' := a.component ht i j b k hx
    split
    next h => exact (a.pr_proj ..).sign_apply_ker (by rwa [ite_eq_left h] at hx')
    next h => exact (a.pr_proj ..).sign_apply_im (by rwa [ite_eq_right h] at hx')
  next h =>
    rw [not_not.mp h, zero_mul]
    exact eigenSign_id (a.kernel_le ht ..)

/-! Site and record cores. -/

variable [C.Rectangle] [Fintype J]

open scoped Classical in
/-- The pair rectangle of kernel cuts for the record when it fits `π`, and zero otherwise. -/
def site (π : Equiv.Perm J) (r : Record J) : C.Cut :=
  if r.Fits π then t.V.pairRect π fun i => a.kernel i (π i) (r.l i)
  else ⊥

open scoped Classical in
theorem site_le (π r) : a.site π r ≤ t.Z.full := by
  rw [site]
  split
  · exact ht.good.pairRect_le ..
  · exact bot_le

open scoped Classical in
theorem site_span (π r) : a.site π r ⊔ t.siteLo π r = t.siteHi π r := by
  rw [sup_comm, site, Test.siteLo, Test.siteHi]
  split
  · exact ht.wingLo_span (fun _ => a.span ht ..)
  · rw [bot_sup_eq]

open scoped Classical in
theorem site_length [C.Length] [C.ProductLength] (π r) :
    len (a.site π r) = t.mass π r := by
  rw [site, Test.mass]
  split
  · rw [ht.good.len_pairRect (fun _ => a.kernel_le ht ..)]
    refine prod_congr rfl fun i _ => ?_
    rw [Test.weight, ← a.span ht, eq_sub_iff_add_eq, add_comm,
      ← len_val, (a.disjoint ..).eq_bot, Cut.len_bot, zero_add]
  · exact Cut.len_bot

open scoped Classical in
theorem site_eigen [C.Reg] (k s u π r) :
    (t.V.pairZip t.V π (a.mask k s u)).EigenSign (a.site π r) (parity k s u r) := by
  rw [site]
  split
  next h =>
    rw [parity_eq k s u h]
    exact ht.good.pairZip_eigenSign (a.mask_on k s u) (fun _ => a.mask_eigen ht k s u _ _ _)
  next => exact eigenSign_bot _ _

variable {Λ : Type} [Fintype Λ] (X : C.Stack Λ) (π : Λ → Equiv.Perm J)

open scoped Classical in
/-- The box over sectors of the site cuts of the record times the full sector. -/
def core (r : Record J) : C.Cut :=
  (X.tensorLeft t.Z).box fun i => a.site (π i) r * (X.part i).full

open scoped Classical in
theorem action_eigen [C.Reg] (k s u r) :
    (t.V.action t.V X π (a.mask k s u)).EigenSign (a.core X π r) (parity k s u r) :=
  X.ride_eigenSign (fun _ => ht.good.pairZip_on ht.good ..) (fun _ => a.site_le ht ..)
    (fun _ => a.site_eigen ht k s u _ r)

omit ht
variable [C.Length] [C.ProductLength] [C.PureRects] {X π} {d : Display t X π}

open scoped Classical in
theorem cores (hd : d.Valid) : d.Cores (a.core X π) where
  span r := by
    rw [core, hd.test.recLo_box, hd.test.recHi_box, ← Stack.box_sup]
    simp_rw [← Cut.sup_mul_cut, a.site_span hd.test]
  length r := by
    rw [core, Stack.len_box _ (by intro i; have := a.site_le hd.test; wt), Stack.rk_total]
    refine sum_congr rfl fun i _ => ?_
    rw [Cut.len_mul (a.site_le hd.test ..) le_rfl, a.site_length hd.test,
      Ob.len_full, hd.rank_part]
  stable r s := by
    rw [core, Arr.map_comp, Stack.map_pr_box']
    exact le_trans (map_mono _ inf_le_left)
      ((X.tensorLeft t.Z).map_inc_le_box (fun i => a.site (π i) r * (X.part i).full) s)

end Divider

/-! Grading costs little when enough signs are cheap. -/

section
variable [C.Length] [C.Complete] [Fintype J] [LinearOrder J]

omit [Fintype J] in
open scoped Classical in
theorem graded_split [Finite J] (X : C.Stack J) {U} (hu : U ≤ X.total.full)
    (h : ∀ A, X.SplitInd U A) : X.gradedCut U = U := by
  cases nonempty_fintype J
  refine (eq_of_len_eq ?_ (X.len_gradedCut hu).symm).symm
  intro x hx
  rw [← X.sum_diagInd_apply id (hu hx)]
  refine Cut.sum_mem _ (fun i _ => ?_)
  apply X.map_inc_le_box (X.gradeCut U) i
  rw [X.map_inc_gradeCut, ← X.mask_singleton]
  have hy := (h {i}).mem hx
  exact ⟨hy.2, (show U ≤ _ from le_sup_right) hy.1⟩

omit [Fintype J] in
open scoped Classical in
theorem graded_dist [Finite J] {K : Type} [Fintype K]
    (X : C.Stack J) (g : C.NoTwo) (F : X.total.Flag) {B : ℝ} (hB : 0 ≤ B)
    (b : J → K → ZMod 2) (hb : Function.Injective b)
    (h : ∀ u : K → ZMod 2, X.dispSign F (fun i => ∑ j, u j * b i j) ≤ B) :
    dist (X.gradedFlag F) F ≤ 2 * B := by
  cases nonempty_fintype J
  obtain ⟨y,d,e⟩ := X.exists_splitInd_bits F g b
  have hy : dist F y ≤ B :=
    le_of_sq_le_sq (d.trans (expect_le univ_nonempty fun u _ =>
      pow_le_pow_left₀ (X.dispSign_nonneg ..) (h u) _)) hB
  have he : X.gradedFlag y = y := atCut_ext fun t =>
    (X.atCut_gradedFlag ..).trans (graded_split X (y.atCut_le t) fun A => by
      simpa only [Set.preimage_image_eq _ hb] using e (b '' A) t)
  rw [two_mul]
  apply (dist_triangle _ y _).trans
  refine add_le_add ?_ ((dist_comm ..).le.trans hy)
  simpa only [he] using (X.via_gradedFlag.dist_map_le F y).trans hy

end

namespace Divider
variable [C.Length] [C.Complete] [Fintype J]

open scoped Classical in
theorem graded_record (X : C.Stack (Record J)) (g : C.NoTwo) (F : X.total.Flag)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k s u, X.dispSign F (parity k s u) ≤ B) :
    dist (X.gradedFlag F) F ≤ 2 * ((B+B)+(B+B)) := by
  refine graded_dist X g F (by positivity) code code_injective (fun u => ?_)
  let p (k s) := parity k s fun i => u (k,s,i)
  have e : (fun r => ∑ j, u j * code r j) =
      (p true true + p true false) + (p false true + p false false) := by
    funext r
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rfl
  rw [e]
  have le (k) : X.dispSign F (p k true + p k false) ≤ B+B :=
    (X.dispSign_add_le ..).trans (add_le_add (h ..) (h ..))
  exact (X.dispSign_add_le ..).trans (add_le_add (le _) (le _))

/-! Conclude via the grid criterion. -/

open Arr
variable [C.Tensor] [C.Rectangle] [C.Reg] [C.ProductLength] [C.PureRects]
variable {t : Test C J} (a : Divider t)
variable {Λ : Type} [Fintype Λ] {X : C.Stack Λ} {π : Λ → Equiv.Perm J} {d : Display t X π}

open scoped Classical in
public theorem close (hd : d.Valid) (g : C.NoTwo)
    {F : X.total.Flag} {δ : ℝ} (hδ : 0 ≤ δ) (hc : a.Cheap X π F δ) :
    d.Close F δ := by
  obtain ⟨G,hG,hgrade⟩ := (a.cores hd).grid hd
  apply G.close hgrade
  let B := δ / 8 * Real.sqrt (t.Z.rk * X.total.rk)
  have hB : 0 ≤ B := by unfold B; positivity
  refine (graded_record G.rows g _ hB ?_).trans (le_of_eq <| by unfold B; ring)
  intro k s u
  have e : t.V.action t.V X π (a.mask k s u) = G.rows.diagSign (parity k s u) := by
    refine G.rows.inc_ext (t.V.action_on ..) (G.rows.diagSign_on _) (fun r => ?_)
    rw [Stack.diagSign_inc, ← eigenSign_im, hG]
    · exact a.action_eigen hd.test X π k s u r
    · rw [Weave.tgt_action, Stack.tgt_inc]
      rfl
  have h := hc k s u
  rw [Weave.toll, e] at h
  exact h

end Divider
end MRP
end OAI.NumberTheory.BSD.RADCOM
