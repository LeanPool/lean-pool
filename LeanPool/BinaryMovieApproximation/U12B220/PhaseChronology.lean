/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B197.PhysicalDurations
public import LeanPool.BinaryMovieApproximation.U12B216.TargetCompletion
public import LeanPool.BinaryMovieApproximation.U12B216.NativeFlux

/-! Literal actual color sequence of the CP49 chronological ray: its
phase clocks are all consecutive genuine observed flips, not an
extra jump process or a presumption about flank independence. -/

@[expose] public section
namespace U12B220
open Set MeasureTheory Filter A62U12.Ideal A62U12.Path
open U12B176 U12B179 U12B182 U12B188 U12B191 U12B194 U12B197
open scoped ENNReal Topology
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem visible_up (d : X → Bool) (f : RegularPath X) (t : ℝ) :
    Jump (U12B213.colorFilm d f) false true t↔ingress d f t :=
  U12B182.color_ingress d f t

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem visible_down (d : X → Bool) (f : RegularPath X) (t : ℝ) :
    Jump (U12B213.colorFilm (opp d) f) true false t↔ingress d f t := by
  rw [←visible_up d f t]
  constructor
  · rintro ⟨_,eq,a,at',z⟩
    exact ⟨by decide,by simpa [U12B213.colorFilm,opp] using eq,a,at',
        fun s as' st=>by simpa [U12B213.colorFilm,opp] using z s as' st⟩
  · rintro ⟨_,eq,a,at',z⟩
    exact ⟨by decide,by simpa [U12B213.colorFilm,opp] using eq,a,at',
        fun s as' st=>by simpa [U12B213.colorFilm,opp] using z s as' st⟩

open scoped Classical in
omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem visible_jump (d : X → Bool) (f : RegularPath X) (t : ℝ) :
    (∃ x e,Jump (U12B213.colorFilm (opp d) f) x e t)↔ingress d f t∨ingress (opp d) f t := by
  classical
  constructor
  · rintro ⟨x,e,J⟩
    cases x <;> cases e
    · exact (J.1 rfl).elim
    · exact Or.inr ((visible_up (opp d) f t).mp J)
    · exact Or.inl ((visible_down d f t).mp J)
    · exact (J.1 rfl).elim
  · intro H
    rcases H with h|h
    · exact ⟨true,false,(visible_down d f t).mpr h⟩
    · exact ⟨false,true,(visible_up (opp d) f t).mpr h⟩

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem phaseClock_strict (d : X → Bool) (f : RegularPath X)
    (ready : fullReady (wholeMovie f)) (bd : Bilateral d f) (be : Bilateral (opp d) f)
    (root : ingress d f 0) : StrictMono (fun j=>phaseClock d j f) := by
  let h := physical_flip_reaches d f bd root ready
  intro j k le
  change phaseClock d j f<phaseClock d k f
  rw [phase_clock_read d f ready bd be root h j,phase_clock_read d f ready bd be root h k]
  exact clock_strict _ ready (cut_strict d _ h le)

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem phaseClock_is_visible_jump (d : X → Bool) (f : RegularPath X)
    (bd : Bilateral d f) (be : Bilateral (opp d) f) (root : ingress d f 0) (j : ℕ) :
    ∃ x e,Jump (U12B213.colorFilm (opp d) f) x e (phaseClock d j f) := by
  apply (visible_jump d f _).mpr
  unfold phaseClock
  split
  · exact Or.inl (walk_literal d _ f bd root).1
  · exact Or.inr ((physical_reroot_match d (j/2) f bd be).forward 0 root).1

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem phaseClock_no_visible_jump (d : X → Bool) (f : RegularPath X)
    (ready : fullReady (wholeMovie f)) (bd : Bilateral d f) (be : Bilateral (opp d) f)
    (root : ingress d f 0) (j : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (phaseClock d j f) (phaseClock d (j + 1) f)) :
    ∀ x e,¬Jump (U12B213.colorFilm (opp d) f) x e s := by
  intro x e J
  have two := (visible_jump d f s).mp ⟨x,e,J⟩
  obtain ⟨a,b,Ja⟩ : ∃ a b,Jump f a b s := by
    rcases two with ⟨a,b,_,_,j⟩|⟨a,b,_,_,j⟩ <;> exact ⟨a,b,j⟩
  let m := wholeMovie f
  let h := physical_flip_reaches d f bd root ready
  let c := clockTime m
  have Ha := phase_clock_read d f ready bd be root h j
  have Hb := phase_clock_read d f ready bd be root h (j+1)
  rw [Ha,Hb] at hs
  have S : StrictMono c := clock_strict m ready
  have pos : 0<s := (S.monotone (Nat.zero_le (cut d m h j))).trans_lt hs.1
  obtain ⟨n,hn⟩:=actual_jump_seen f ready pos Ja
  change s=c (n+1) at hn
  change s∈Ioo (c (cut d m h j)) (c (cut d m h (j+1))) at hs
  rw [hn] at hs
  have AA : cut d m h j<n+1 := S.lt_iff_lt.mp hs.1
  have BB : n+1<cut d m h (j+1) := S.lt_iff_lt.mp hs.2
  have H0 := cut_plateau d m h (j:=j) (i:=n) (by omega) (by omega)
  have H1 := cut_plateau d m h (j:=j) (i:=n+1) (by omega) BB
  have hflip : flipCount d m n=1 := by
    rw [hn] at two
    rcases two with a|b
    · obtain ⟨a,b⟩:=(ingress_clock_iff d f ready n).mp a
      simp [m,flipCount,a,b]
    · obtain ⟨a,b⟩:=(ingress_clock_iff (opp d) f ready n).mp b
      have ea : d (atState n m)=true := by simpa [m,opp] using a
      have eb : d (atState (n+1) m)=false := by simpa [m,opp] using b
      simp [flipCount,ea,eb]
  have eq := switches_succ d m n
  omega

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem phaseClock_center (d : X → Bool) {k : ℕ} (hk : 0 < k) (f : RegularPath X) :
    phaseClock d (2*k-1) f=toCentral d (k-1) (0,f) := by
  have E : 2*k-1=2*(k-1)+1 := by omega
  rw [E]
  have D : (2*(k-1)+1)/2=k-1 := by omega
  have M : (2*(k-1)+1)%2≠0 := by omega
  simp only [phaseClock,D,M,ite_false]

end
end U12B220
