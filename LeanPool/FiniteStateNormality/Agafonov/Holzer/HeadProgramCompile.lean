/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadProgramGraphs

/-!
# Head Program Compile
-/

@[expose] public section

namespace Agafonov.Holzer

open Relation

noncomputable section

/-- A primitive graph consists of one internal node and the
distinct return labels. Each action reaches a return directly. -/
def headAtom {k : ℕ} {ρ : Type}
    (rows : HolzerView Bool k → List (ρ × BpMotion k)) : HeadGraph k ρ where
  Node := Unit
  finiteNode := inferInstance
  entry := ()
  edges := fun _ v => (rows v).map (fun a => (Sum.inr a.1,a.2))

theorem headAtom_eval {k : ℕ} {ρ : Type}
    (rows : HolzerView Bool k → List (ρ × BpMotion k))
    (w : List Bool) (u : HeadPos k w.length) (r : ρ) (v : HeadPos k w.length) :
    (headAtom rows).Eval w u r v ↔
      ∃ m, (r,m) ∈ rows (fun i => HolzerRead w (u i)) ∧ HeadMotionRel w m u v := by
  constructor
  · intro h
    change ReflTransGen (BpStep w (headAtom rows).table)
      (Sum.inl (),u) (Sum.inr r,v) at h
    rcases h.cases_head with he | ⟨⟨x,z⟩,hs,ht⟩
    · have hh := congrArg Prod.fst he
      cases hh
    · obtain ⟨m,hm,hd⟩ := (headBpStep_iff w (headAtom rows).table (.inl ()) x u z).mp hs
      change (x,m) ∈ (rows (fun i => HolzerRead w (u i))).map
        (fun a => (Sum.inr a.1,a.2)) at hm
      obtain ⟨⟨a,b⟩,ha,he⟩ := List.mem_map.mp hm
      have hx : Sum.inr a = x := congrArg Prod.fst he
      have hb : b = m := congrArg Prod.snd he
      subst x
      subst b
      have hend := headPath_blocked
        (headGraph_return_blocked (headAtom rows) w a z) ht
      have har : a = r := Sum.inr.inj (congrArg Prod.fst hend)
      have hz : z = v := congrArg Prod.snd hend
      subst a
      subst z
      exact ⟨m,ha,hd⟩
  · rintro ⟨m,hm,hd⟩
    apply ReflTransGen.single
    apply (headBpStep_iff w (headAtom rows).table (.inl ()) (.inr r) u v).mpr
    refine ⟨m,?_,hd⟩
    change (Sum.inr r,m) ∈ (rows (fun i => HolzerRead w (u i))).map
      (fun a => (Sum.inr a.1,a.2))
    exact List.mem_map.mpr ⟨(r,m),hm,rfl⟩

theorem headAtom_functional {k : ℕ} {ρ : Type}
    (rows : HolzerView Bool k → List (ρ × BpMotion k))
    (h : ∀ v a, a ∈ rows v → ∀ b, b ∈ rows v → a = b) :
    BpFunctional (headAtom rows).table := by
  intro s v a b ha hb
  cases s with
  | inr r =>
      change a ∈ ([] : List _) at ha
      exact (List.not_mem_nil ha).elim
  | inl x =>
      change a ∈ (rows v).map (fun c => (Sum.inr c.1,c.2)) at ha
      change b ∈ (rows v).map (fun c => (Sum.inr c.1,c.2)) at hb
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
      rw [h v c hc d hd]

/-- Head graph that returns one of the values allowed by the current tape view. -/
def headReturnGraph {k : ℕ} {ρ : Type}
    (choices : HolzerView Bool k → List ρ) : HeadGraph k ρ :=
  headAtom (fun v => (choices v).map (fun r => (r,bpStay k)))

theorem headReturnGraph_eval {k : ℕ} {ρ : Type}
    (choices : HolzerView Bool k → List ρ)
    (w : List Bool) (u : HeadPos k w.length) (r : ρ) (v : HeadPos k w.length) :
    (headReturnGraph choices).Eval w u r v ↔
      r ∈ choices (fun i => HolzerRead w (u i)) ∧ v = u := by
  unfold headReturnGraph
  rw [headAtom_eval]
  constructor
  · rintro ⟨m,hm,hd⟩
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hm
    have har : a = r := congrArg Prod.fst he
    have hbm : bpStay k = m := congrArg Prod.snd he
    subst a
    subst m
    exact ⟨ha,(headMotion_stay w u v).mp hd⟩
  · rintro ⟨hr,hv⟩
    subst v
    exact ⟨bpStay k,List.mem_map.mpr ⟨r,hr,rfl⟩,
      (headMotion_stay w u u).mpr rfl⟩

theorem headReturnGraph_functional {k : ℕ} {ρ : Type}
    (choices : HolzerView Bool k → List ρ)
    (h : ∀ v a, a ∈ choices v → ∀ b, b ∈ choices v → a = b) :
    BpFunctional (headReturnGraph choices).table := by
  apply headAtom_functional
  intro v a ha b hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  rw [h v r hr s hs]

theorem headReturnGraph_single {k : ℕ} {ρ : Type}
    (f : HolzerView Bool k → ρ) :
    BpFunctional (headReturnGraph (fun v => [f v])).table := by
  apply headReturnGraph_functional
  intro v a ha b hb
  exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm

/-- Sequential composition is a finite network indexed by Option:
none is the first program, some s is the continuation for result s. -/
def headBindResult (σ ρ : Type) : Option σ → Type
  | none => σ
  | some _ => ρ

/-- Dependent family of graphs used to sequence a return and its continuation. -/
def headBindFamily {k : ℕ} {σ ρ : Type}
    (G : HeadGraph k σ) (H : σ → HeadGraph k ρ) :
    (i : Option σ) → HeadGraph k (headBindResult σ ρ i)
  | none => G
  | some s => H s

/-- Route the first graph's return to a continuation or return the final value. -/
def headBindRoute (σ ρ : Type) :
    (i : Option σ) → headBindResult σ ρ i → Option σ ⊕ ρ
  | none, s => .inl (some s)
  | some _, r => .inr r

/-- Compose a head graph with a continuation graph for each return value. -/
def headBindGraph {k : ℕ} {σ ρ : Type} [Fintype σ]
    (G : HeadGraph k σ) (H : σ → HeadGraph k ρ) : HeadGraph k ρ :=
  headNetGraph (headBindFamily G H) (headBindRoute σ ρ) none

theorem headBindGraph_eval {k : ℕ} {σ ρ : Type} [Fintype σ]
    (G : HeadGraph k σ) (H : σ → HeadGraph k ρ)
    (w : List Bool) (u : HeadPos k w.length) (r : ρ) (v : HeadPos k w.length) :
    (headBindGraph G H).Eval w u r v ↔
      ∃ s z, G.Eval w u s z ∧ (H s).Eval w z r v := by
  let B := headBindFamily G H
  let route := headBindRoute σ ρ
  change (headNetGraph B route none).Eval w u r v ↔ _
  rw [headNetGraph_eval]
  constructor
  · intro h
    obtain ⟨s,z,hp,ht⟩ := (headNetExec_unfold B route w none u r v).mp h
    change HeadNetExec B route w (some s) z r v at ht
    obtain ⟨a,p,hq,he⟩ := (headNetExec_unfold B route w (some s) z r v).mp ht
    change a = r ∧ p = v at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨s,z,hp,hq⟩
  · rintro ⟨s,z,hp,hq⟩
    have hnext : HeadNetExec B route w (some s) z r v :=
      .done hq rfl
    exact .again hp rfl hnext

theorem headBindGraph_functional {k : ℕ} {σ ρ : Type} [Fintype σ]
    (G : HeadGraph k σ) (H : σ → HeadGraph k ρ)
    (hG : BpFunctional G.table) (hH : ∀ s, BpFunctional (H s).table) :
    BpFunctional (headBindGraph G H).table := by
  apply headNet_functional
  intro i
  cases i with
  | none => exact hG
  | some s => exact hH s

/-- A loop is a finite network whose routing function is precisely
the distinction between continuation and returned value. -/
def headLoopGraph {k : ℕ} {σ ρ : Type} [Fintype σ]
    (G : σ → HeadGraph k (σ ⊕ ρ)) (s : σ) : HeadGraph k ρ :=
  headNetGraph G (fun _ a => a) s

theorem headLoopGraph_eval {k : ℕ} {σ ρ : Type} [Fintype σ]
    (G : σ → HeadGraph k (σ ⊕ ρ)) (s : σ)
    (w : List Bool) (u : HeadPos k w.length) (r : ρ) (v : HeadPos k w.length) :
    (headLoopGraph G s).Eval w u r v ↔
      HeadNetExec G (fun _ a => a) w s u r v :=
  headNetGraph_eval G (fun _ a => a) w s u r v

theorem headLoopGraph_functional {k : ℕ} {σ ρ : Type} [Fintype σ]
    (G : σ → HeadGraph k (σ ⊕ ρ)) (s : σ)
    (h : ∀ i, BpFunctional (G i).table) :
    BpFunctional (headLoopGraph G s).table :=
  headNet_functional G (fun _ a => a) s h

/-- Compile by structural recursion over the finite syntax. The
loop constructor only recursively compiles its finite body family.
It does not recursively compile the loop itself (Holzer, Theorem 6). -/
def headGraph {k : ℕ} {ρ : Type} (p : HeadProg k ρ) : HeadGraph k ρ := by
  induction p with
  | ret r => exact headReturnGraph (fun _ => [r])
  | fail => exact headReturnGraph (fun _ => [])
  | act m => exact headAtom (fun _ => [((),m)])
  | read i => exact headReturnGraph (fun v => [headMarkInput (v i)])
  | pick S => exact headReturnGraph (fun _ => S.toList)
  | @bind σ ρ F p f ihp ihf =>
      letI : Fintype σ := F
      exact headBindGraph ihp ihf
  | @loop σ ρ F body s ih =>
      letI : Fintype σ := F
      exact headLoopGraph ih s

/-- These equations expose the recursion at the semantic boundary. -/
theorem headGraph_ret {k : ℕ} {ρ : Type} (r : ρ) :
    headGraph (.ret r : HeadProg k ρ) = headReturnGraph (fun _ => [r]) := rfl

theorem headGraph_fail {k : ℕ} {ρ : Type} :
    headGraph (.fail : HeadProg k ρ) = headReturnGraph (fun _ => []) := rfl

theorem headGraph_act {k : ℕ} (m : Fin k → HolzerDir) :
    headGraph (.act m) = headAtom (fun _ => [((),m)]) := rfl

theorem headGraph_read {k : ℕ} (i : Fin k) :
    headGraph (.read i) = headReturnGraph (fun v => [headMarkInput (v i)]) := rfl

theorem headGraph_pick {k : ℕ} {ρ : Type} (S : Finset ρ) :
    headGraph (.pick S : HeadProg k ρ) = headReturnGraph (fun _ => S.toList) := rfl

theorem headGraph_bind {k : ℕ} {σ ρ : Type} (F : Fintype σ)
    (p : HeadProg k σ) (f : σ → HeadProg k ρ) :
    headGraph (.bind F p f) = @headBindGraph k σ ρ F (headGraph p)
      (fun s => headGraph (f s)) := rfl

theorem headGraph_loop {k : ℕ} {σ ρ : Type} (F : Fintype σ)
    (body : σ → HeadProg k (σ ⊕ ρ)) (s : σ) :
    headGraph (.loop F body s) = @headLoopGraph k σ ρ F
      (fun t => headGraph (body t)) s := rfl

/-- Every finite successful source evaluation lifts. Induction is
on the evaluation derivation, which includes the finite continuation
evaluation in the loopAgain case. -/
theorem headGraph_complete {k : ℕ} (w : List Bool)
    {ρ : Type} {p : HeadProg k ρ} {u v : HeadPos k w.length} {r : ρ}
    (h : HeadExec w p u r v) :
    (headGraph p).Eval w u r v := by
  induction h with
  | ret r u =>
      rw [headGraph_ret, headReturnGraph_eval]
      exact ⟨List.mem_singleton_self _,rfl⟩
  | act hm =>
      rw [headGraph_act, headAtom_eval]
      exact ⟨_,List.mem_singleton_self _,hm⟩
  | read i u =>
      rw [headGraph_read, headReturnGraph_eval]
      exact ⟨List.mem_singleton_self _,rfl⟩
  | pick u hr =>
      rw [headGraph_pick, headReturnGraph_eval]
      exact ⟨Finset.mem_toList.mpr hr,rfl⟩
  | @bind σ ρ F p f u v z s r hp hf ihp ihf =>
      let : Fintype σ := F
      rw [headGraph_bind, headBindGraph_eval]
      exact ⟨s,v,ihp,ihf⟩
  | @loopDone σ ρ F body s r u v hp ih =>
      let : Fintype σ := F
      rw [headGraph_loop, headLoopGraph_eval]
      exact .done ih rfl
  | @loopAgain σ ρ F body s t r u v z hp hh ihp ihh =>
      let : Fintype σ := F
      rw [headGraph_loop, headLoopGraph_eval] at ihh ⊢
      exact .again ihp rfl ihh

/-- Every compiled return is justified by the big-step semantics.
Structural induction on syntax supplies the body hypotheses; the
loop case then inducts on the finite network evaluation. -/
theorem headGraph_sound {k : ℕ} {ρ : Type} (p : HeadProg k ρ) :
    ∀ (w : List Bool) (u v : HeadPos k w.length) (r : ρ),
      (headGraph p).Eval w u r v → HeadExec w p u r v := by
  induction p with
  | ret a =>
      intro w u v r h
      rw [headGraph_ret, headReturnGraph_eval] at h
      obtain ⟨hr,hv⟩ := h
      subst v
      have he := List.mem_singleton.mp hr
      subst r
      exact .ret a u
  | fail =>
      intro w u v r h
      rw [headGraph_fail, headReturnGraph_eval] at h
      exact (List.not_mem_nil h.1).elim
  | act m =>
      intro w u v r h
      cases r
      rw [headGraph_act, headAtom_eval] at h
      obtain ⟨b,hb,hm⟩ := h
      have he : b = m := congrArg Prod.snd (List.mem_singleton.mp hb)
      subst b
      exact .act hm
  | read i =>
      intro w u v r h
      rw [headGraph_read, headReturnGraph_eval] at h
      obtain ⟨hr,hv⟩ := h
      subst v
      have he := List.mem_singleton.mp hr
      subst r
      exact .read i u
  | pick S =>
      intro w u v r h
      rw [headGraph_pick, headReturnGraph_eval] at h
      obtain ⟨hr,hv⟩ := h
      subst v
      exact .pick u (Finset.mem_toList.mp hr)
  | @bind σ ρ F p f ihp ihf =>
      let : Fintype σ := F
      intro w u v r h
      rw [headGraph_bind, headBindGraph_eval] at h
      obtain ⟨s,z,hp,hq⟩ := h
      exact .bind (ihp w u z s hp) (ihf s w z v r hq)
  | @loop σ ρ F body s ih =>
      let : Fintype σ := F
      intro w u v r h
      rw [headGraph_loop, headLoopGraph_eval] at h
      induction h with
      | @done i e u v r hp he =>
          have hb := ih i w u v e hp
          change e = Sum.inr r at he
          subst e
          exact .loopDone hb
      | @again i j e u z v r hp he hn ihnext =>
          have hb := ih i w u z e hp
          change e = Sum.inl j at he
          subst e
          exact .loopAgain hb ihnext

theorem headGraph_eval {k : ℕ} {ρ : Type} (p : HeadProg k ρ)
    (w : List Bool) (u v : HeadPos k w.length) (r : ρ) :
    (headGraph p).Eval w u r v ↔ HeadExec w p u r v :=
  ⟨headGraph_sound p w u v r,headGraph_complete w⟩

/-- Syntactic determinism gives raw table functionality on every
view, not merely uniqueness of successful execution results. -/
theorem headGraph_functional {k : ℕ} {ρ : Type} {p : HeadProg k ρ}
    (h : HeadDet p) : BpFunctional (headGraph p).table := by
  induction h with
  | ret r =>
      rw [headGraph_ret]
      exact headReturnGraph_single _
  | fail =>
      rw [headGraph_fail]
      apply headReturnGraph_functional
      intro v a ha b hb
      exact (List.not_mem_nil ha).elim
  | act m =>
      rw [headGraph_act]
      apply headAtom_functional
      intro v a ha b hb
      exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
  | read i =>
      rw [headGraph_read]
      exact headReturnGraph_single _
  | pick S hS =>
      rw [headGraph_pick]
      apply headReturnGraph_functional
      intro v a ha b hb
      exact hS a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb)
  | @bind σ ρ F p f hp hf ihp ihf =>
      let : Fintype σ := F
      rw [headGraph_bind]
      exact headBindGraph_functional _ _ ihp ihf
  | @loop σ ρ F body s hb ih =>
      let : Fintype σ := F
      rw [headGraph_loop]
      exact headLoopGraph_functional _ _ ih


end

end Agafonov.Holzer
