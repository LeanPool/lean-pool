/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Trip.Lineup
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Absorption step for steadiness -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

open scoped Classical in
private lemma clean4 {E : LEX.Env} {A B C D}
    {a : Station E.C A} {b : Station E.C B} {c : Station E.C C}
    (w : E.Root) (x : E.Seat a) (y : E.Seat b) (z : E.Seat c)
    (n : [w, x.root, y.root, z.root].Nodup)
    {f : E.Ω → D} (l : L₀ {w,x.root,y.root,z.root} f) :
    (start {w,x.root,y.root,z.root}).H
      (tap w.sym + tap x.sym + tap y.sym + tap z.sym) f = H₀ {w,x.root,y.root,z.root} f := by
  let s := ({w,x.root,y.root,z.root} : Finset _)
  have e : rootsTest s 0 =
      tap w.sym + tap x.root.sym + tap y.root.sym + tap z.root.sym := by
    simp at n
    unfold s
    rw [rootsTest_insert,rootsTest_insert,rootsTest_insert,rootsTest_singleton]
    · abel
    all_goals simp; tauto
  let t := tap w.sym + tap x.sym + tap y.sym + tap z.sym
  have a : (start s).Knows t (rootsTest s 0) :=
    .le (e.symm ▸ add_le_add (add_le_add (add_le_add le_rfl (x.from_root _))
      (y.from_root _)) (z.from_root _))
  have b : (start s).Knows (rootsTest s 0) t :=
    .le (e.symm ▸ add_le_add (add_le_add (add_le_add le_rfl (x.to_root _))
      (y.to_root _)) (z.to_root _))
  have h := good_roots s 0
  exact (H_congr h (h.transfer a b) l b a).symm

open scoped Classical in
/-- Expedition absorption from plain steadiness or gate crossing. -/
lemma absorb (h : t.toTheater.House)
    (k) (x z : q.Seat (.key k)) (f : t.Motor r)
    (n : [y t r, x.root, z.root, f.root].Nodup) :
    (start {y t r,x.root,z.root,f.root}).H (tap (y t r).sym + tap x.sym + tap z.sym + tap f.sym)
      (q.issue (.key k) x - t.pass f _ (q.issue (.key k) z))
      ≤ q.cast.rate (.key k) + t.I.dust := by
  let s : Finset _ := {y t r,x.root,z.root,f.root}
  have mx : x.root ∈ s := by simp [s]
  have mz : z.root ∈ s := by simp [s]
  have mf : f.root ∈ s := by simp [s]
  by_cases p : t.plain r (.key k)
  · rw [q.plain p,q.plain p,sub_eq_add_neg]
    have d : x.root ≠ z.root ∧ x.root ≠ f.root ∧ z.root ≠ f.root := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n
      exact ⟨n.2.1.1, n.2.1.2, n.2.2.1⟩
    let w : Hinge (q.supplier k) :=
      ⟨z,x,f,d.1.symm,d.2.2,d.2.1,false⟩
    have e : w.roots ⊆ s := Finset.union_subset (Finset.union_subset
      (Finset.singleton_subset_iff.mpr mz) (Finset.singleton_subset_iff.mpr mx))
      (Finset.singleton_subset_iff.mpr mf)
    exact le_trans ((clean4 _ x z f n (L₀_sub e w.z.live)).trans
      (H₀_subset e w.z.live)).le (sub_le_iff_le_add'.mp (q.steady h p w))
  obtain ⟨a,rfl⟩ := loud_key p
  change GateSeat t r at x z
  let o : (t.clean r s).Band := ⟨horn t r,L₀_mem _ (show y t r ∈ s by simp [s])⟩
  let g : (t.clean r s).Gear := ⟨f,L₀_mem _ mf⟩
  let d := o.graph (fix a) (x.sing mx) - g.go (o.graph (fix a) (z.sing mz))
  rw [(q.quality h.rolling).gate_rate]
  exact (clean4 _ x z f n d.live).le.trans (o.absorb g (fixed a) _ _)

end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
