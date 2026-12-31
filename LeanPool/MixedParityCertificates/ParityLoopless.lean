/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityGreedy

/-!
# A multiplicity bound on nonloops only

There may be arbitrarily many input loops at a vertex. Finiteness gives a
temporary cap for the terminal graph. Its zero rows have disappeared, so
the sharp cap on distinct ends then applies to every remaining pair.
-/

@[expose] public section
namespace ParityLoopless

open ParityForcing ParityModel ParityCover ParityOddBlock ParityGreedy
  ParityLayerBound

variable {r f n μ k : Nat} {G K : Graph} {V E : Type}

/-- At most mu copies in G join each pair of distinct vertex numbers, with loops unrestricted. -/
def OffDiagonal (G : Graph) (μ : Nat) : Prop :=
  ∀ u v, u ≠ v → AtMost (fun c => G c ∧ Ends c u v) μ

/-- At most mu network edges join any two distinct vertices, counting both endpoint orders. -/
def NonloopCap (M : Network V E r) (μ : Nat) : Prop :=
  ∀ u v, u ≠ v → AtMost (fun e => M.Meets e u v) μ

/-- This bound can be much larger than μ. It is used only to rule out
zero rows in a terminal support. -/
theorem coarse (finite : AtMost K n) : Cap K n :=
  fun _ _ => sub_slots finite (fun _ h => h.1)

theorem no_loops (done : Terminal r f K) (finite : AtMost K n) :
    ∀ e, K e → e.lo ≠ e.hi :=
  fun _ he => done.no_loop (coarse finite) he

theorem terminal_cap (done : Terminal r f K) (finite : AtMost K n)
    (sub : ∀ e, K e → G e) (cap : OffDiagonal G μ) : Cap K μ := by
  intro x y
  by_cases eq : x = y
  · subst y
    have none (e : Copy) (h : K e ∧ Ends e x x) : False := by
      have ne := no_loops done finite e h.1
      rcases h.2 with ⟨lo, hi⟩ | ⟨lo, hi⟩
      · exact ne (lo.trans hi.symm)
      · exact ne (lo.trans hi.symm)
    exact weaken (slots_empty (B := fun e => K e ∧ Ends e x x) none) (Nat.zero_le _)
  · exact sub_slots (cap x y eq) (fun e h => ⟨sub e h.1, h.2⟩)

/-- Fault sets and all tests are still relative to the original input G.
In particular, input loops are not silently removed from the fault domain. -/
theorem output (f : Nat) (bounds : Bounded r G) (finite : AtMost G n)
    (cap : OffDiagonal G μ) :
    ∃ K, Deletions r f G K ∧ Terminal r f K ∧ Certificate r f G K ∧
      (∀ e, K e → e.lo ≠ e.hi) ∧
      ∃ out : List Copy, out.Nodup ∧ (∀ c, c ∈ out ↔ K c) ∧
        out.length ≤ ParitySharp.value r f μ := by
  obtain ⟨K, path, done, small⟩ := terminate (r := r) (f := f) .start finite
  have cert := path.certificate bounds
  have sharp := terminal_cap done small cert.sub cap
  have counted := done.bound (fun c hc => bounds c (cert.sub c hc)) sharp small
  exact ⟨K, path, done, cert, no_loops done small, slots_list counted⟩

theorem copy_fits (bounds : Bounded r G) (finite : AtMost G n)
    (cap : OffDiagonal G μ) (le : ParitySharp.value r f μ ≤ k) :
    ParitySharp.Fits r f G k := by
  obtain ⟨K, _, _, cert, _, out, _, mem, len⟩ :=
    ParityLoopless.output f bounds finite cap
  exact ⟨K, cert, out, mem, Nat.le_trans len le⟩

theorem encoded (M : Network V E r) (cap : NonloopCap M μ) :
    OffDiagonal M.input μ := by
  intro x y ne
  by_cases used : ∃ c, M.input c ∧ Ends c x y
  · obtain ⟨c, hc, ends⟩ := used
    have bounds := input_bounds M c hc
    unfold Ends at ends
    obtain ⟨u, hu⟩ := M.onto x (by omega)
    obtain ⟨v, hv⟩ := M.onto y (by omega)
    have diff : u ≠ v := by
      intro eq
      exact ne (hu.symm.trans ((congrArg M.num eq).trans hv))
    refine sub_slots (slots_image M.code (cap u v diff)) ?_
    rintro _ ⟨⟨e, _, rfl⟩, hit⟩
    refine ⟨e, (M.ends_iff e u v).mp ?_, rfl⟩
    rw [hu, hv]
    exact hit
  · exact weaken (slots_empty (B := fun c => M.input c ∧ Ends c x y)
      (fun c hc => used ⟨c, hc⟩)) (Nat.zero_le μ)

/-- The witness is a list of distinct original edge identities and has
no loops. No bound at all on the number of loops enters its length. -/
theorem network_output (M : Network V E r) (f : Nat) (cap : NonloopCap M μ) :
    ∃ out : List E, out.Nodup ∧ (∀ e, e ∈ out → M.src e ≠ M.dst e) ∧
      M.Good f (fun e => e ∈ out) ∧ out.length ≤ ParitySharp.value r f μ := by
  obtain ⟨n, finite⟩ := M.finite
  have small : AtMost M.input n := slots_image M.code finite
  obtain ⟨K, _, _, cert, clean, cs, nd, mem, len⟩ :=
    ParityLoopless.output f (input_bounds M) small (encoded M cap)
  have setEq : (fun c => c ∈ cs) = K := funext fun c => propext (mem c)
  have listed : Certificate r f M.input (fun c => c ∈ cs) := setEq.symm ▸ cert
  obtain ⟨out, same, good⟩ := Network.lift_certificate listed
  have unique : out.Nodup := Network.nodup_of_image_list M.code (by rw [same]; exact nd)
  refine ⟨out, unique, ?_, good, ?_⟩
  · intro e he eq
    have member : M.code e ∈ cs := by
      rw [← same]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    apply clean (M.code e) ((mem _).mp member)
    rw [M.lo, M.hi, eq]
  · rw [← same, List.length_map] at len
    exact len

theorem network_fits (M : Network V E r)
    (cap : ∀ u v, u ≠ v → AtMost (fun e => M.Meets e u v) μ)
    (le : ParitySharp.value r f μ ≤ k) : M.Fits f k := by
  obtain ⟨out, _, _, good, len⟩ := network_output M f cap
  exact ⟨out, good, Nat.le_trans len le⟩

/-! ## Every minimum certificate omits all loops -/

theorem loop_removable (r f m : Nat) (K : Graph) (e : Copy) (loop : e.lo = e.hi) :
    ParityObstruction.Removable r f m K e := by
  refine Or.inr ⟨[], by simp, ?_⟩
  intro free
  obtain ⟨i, _, nz⟩ := free 1 _ (by omega) (ParityRankSplit.closed_span _).zero
  exact nz (by simp [ParityRankSplit.axpy, ParityProject.row, loop])

theorem remove_loop (M : Network V E r) {S : E → Prop} {e : E} (good : M.Good f S)
    (kept : S e) (loop : M.src e = M.dst e) : M.Good f (fun d => S d ∧ d ≠ e) := by
  obtain ⟨n, finite⟩ := M.finite
  have small : AtMost (image M.code S) n :=
    slots_image M.code (sub_slots finite (fun _ _ => trivial))
  obtain ⟨m, copies, _⟩ := copies_at (coarse small) (M.code e)
  have same : (M.code e).lo = (M.code e).hi := by rw [M.lo, M.hi, loop]
  apply Network.good_iff.mpr
  rw [← erase_image]
  exact extend_certificate (input_bounds M) (Network.good_iff.mp good)
    ⟨e, kept, rfl⟩ copies (loop_removable r f m _ _ same)

/-- This works for an arbitrary candidate list, even with duplicate
entries. The new list is charged to the old slots except for e. -/
theorem shorter (M : Network V E r) {out : List E} {e : E}
    (good : M.Good f (fun d => d ∈ out)) (kept : e ∈ out) (loop : M.src e = M.dst e) :
    M.Fits f (out.length-1) := by
  have reduced := remove_loop M good kept loop
  obtain ⟨ds, _, mem, bound⟩ := slots_list ((list_slots out).erase kept)
  have eq : (fun d => d ∈ ds) = (fun d => d ∈ out ∧ d ≠ e) :=
    funext fun d => propext (mem d)
  exact ⟨ds, eq.symm ▸ reduced, bound⟩

theorem minimum_no_loops (M : Network V E r) {out : List E}
    (good : M.Good f (fun d => d ∈ out)) (minimum : ∀ k, M.Fits f k → out.length ≤ k) :
    ∀ e, e ∈ out → M.src e ≠ M.dst e := by
  intro e kept loop
  have diff := minimum _ (shorter M good kept loop)
  cases out with
  | nil => simp at kept
  | cons _ _ =>
    rw [List.length_cons] at diff
    omega

/-! ## Exact thresholds, including the zero cap -/

theorem value_zero (r f : Nat) : ParitySharp.value r f 0 = 0 := by
  have aux (D : Nat) : peak (fun d => totalWeight f 0 d * volume r d) D = 0 := by
    induction D with
    | zero => rfl
    | succ D ih =>
      rw [peak, ih]
      simp [totalWeight]
  exact aux (min (f+2) r)

theorem copy_uniform_iff (r f μ k : Nat) :
    (∀ (G : Graph) (cs : List Copy), (∀ c, c ∈ cs ↔ G c) →
      Bounded r G → OffDiagonal G μ → ParitySharp.Fits r f G k) ↔
        ParitySharp.value r f μ ≤ k := by
  constructor
  · intro all
    by_cases pos : 0 < μ
    · exact (ParityGreedy.uniform_iff r f k pos).mp (fun G cs listed bounds cap =>
        all G cs listed bounds (fun x y _ => cap x y))
    · rw [show μ = 0 by omega, value_zero]
      exact Nat.zero_le k
  · intro le G cs listed bounds cap
    exact copy_fits bounds (slots_of_list listed (Nat.le_refl _)) cap le

theorem network_uniform_iff (r f μ k : Nat) :
    (∀ (V E : Type) (M : Network V E r),
      (∀ u v, u ≠ v → AtMost (fun e => M.Meets e u v) μ) → M.Fits f k) ↔
        ParitySharp.value r f μ ≤ k := by
  constructor
  · intro all
    by_cases pos : 0 < μ
    · exact (ParityGreedy.network_uniform_iff r f k pos).mp
        (fun V E M cap => all V E M (fun x y _ => cap x y))
    · rw [show μ = 0 by omega, value_zero]
      exact Nat.zero_le k
  · exact fun le _ _ M cap => ParityLoopless.network_fits M cap le

/-- At most one edge on each pair of distinct vertices, arbitrary loops. -/
theorem nonloop_simple_iff (r f k : Nat) :
    (∀ (V E : Type) (M : Network V E r),
      (∀ u v, u ≠ v → AtMost (fun e => M.Meets e u v) 1) → M.Fits f k) ↔
        volume r (min (f+2) r) ≤ k := by
  simpa only [ParitySharp.value, simple_value] using
    ParityLoopless.network_uniform_iff r f 1 k

end ParityLoopless
end
