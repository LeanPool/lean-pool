/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MixedParityCertificates.ParityOddBlock
public import LeanPool.MixedParityCertificates.ParitySharp

/-!
# Greedy identity deletion and the surviving support layers

The certificate construction removes one identity at a time. The later
rank accounting removes an entire unordered class at a time from a
separate working set. Its original multiplicity is charged once.
-/

@[expose] public section
namespace ParityGreedy

open ParityForcing ParityModel ParityRankSplit ParityLayerBound
  ParityProject ParityCover ParityObstruction ParityOddBlock

variable {r f μ n m d k : Nat} {G K B R : Graph} {e c : Copy}
  {es a : List Edge} {x : Row}

/-- Every edge identity in B belongs to K. -/
def Sub (B K : Graph) := ∀ e, B e → K e

/-- At most mu identities of K join each unordered pair, including equal endpoints. -/
def Cap (K : Graph) (μ : Nat) := ∀ u v, AtMost (fun c => K c ∧ Ends c u v) μ

/-- No identity in K passes the removal test at its current multiplicity. -/
def Terminal (r f : Nat) (K : Graph) : Prop :=
  ∀ e m, K e → Copies K e m → ¬ Removable r f m K e

theorem sub_slots {α : Type} {P Q : α → Prop}
    (small : AtMost Q n) (sub : ∀ x, P x → Q x) : AtMost P n := by
  obtain ⟨key, bound, inj⟩ := small
  exact ⟨key, fun x h => bound x (sub x h), fun x y h g => inj x y (sub x h) (sub y g)⟩

theorem cap_sub (cap : Cap K μ) (sub : Sub B K) : Cap B μ :=
  fun u v => sub_slots (cap u v) (fun c h => ⟨sub c h.1, h.2⟩)

theorem copies_at (cap : Cap K μ) (e : Copy) : ∃ m, Copies K e m ∧ m ≤ μ := by
  obtain ⟨ds, nd, mem, le⟩ := slots_list (cap e.lo e.hi)
  exact ⟨ds.length, ⟨ds, nd, rfl, mem⟩, le⟩

theorem slots_both {L : Graph} (left : AtMost B n) (right : AtMost R m)
    (cover : ∀ e, L e → B e ∨ R e) : AtMost L (n+m) := by
  obtain ⟨xs, _, hx, nx⟩ := slots_list left
  obtain ⟨ys, _, hy, ny⟩ := slots_list right
  have all : AtMost (fun c => c ∈ xs ++ ys) (n+m) :=
    slots_of_list (xs := xs ++ ys) (fun _ => Iff.rfl) (by rw [List.length_append]; omega)
  refine sub_slots all ?_
  intro e he
  rw [List.mem_append, hx, hy]
  exact cover e he

theorem slots_empty (none : ∀ e, ¬ B e) : AtMost B 0 :=
  ⟨fun _ => 0, fun e h => False.elim (none e h), fun e _ h => False.elim (none e h)⟩

/-! ## A terminal graph from an arbitrary list, repetitions allowed -/

theorem terminate (history : Deletions r f G K) (finite : AtMost K n) :
    ∃ R, Deletions r f G R ∧ Terminal r f R ∧ AtMost R n := by
  induction n generalizing K with
  | zero =>
    refine ⟨K, history, ?_, finite⟩
    obtain ⟨_, bound, _⟩ := finite
    intro e _ he
    exact False.elim (Nat.not_lt_zero _ (bound e he))
  | succ n ih =>
    by_cases step : ∃ e m, K e ∧ Copies K e m ∧ Removable r f m K e
    · obtain ⟨e, m, he, copies, criterion⟩ := step
      have smaller : AtMost (eraseId K e) n := finite.erase he
      obtain ⟨R, path, done, small⟩ := ih (.remove history he copies criterion) smaller
      obtain ⟨key, bound, inj⟩ := small
      exact ⟨R, path, done, key, fun c h => Nat.lt_succ_of_le (Nat.le_of_lt (bound c h)), inj⟩
    · exact ⟨K, history, fun e m he copies test => step ⟨e, m, he, copies, test⟩, finite⟩

theorem greedy (r f : Nat) (input : List Copy) :
    ∃ K, Deletions r f (fun c => c ∈ input) K ∧ Terminal r f K ∧ AtMost K input.length :=
  terminate .start (list_slots input)

/-! ## Tests at one fixed dimension -/

/-- In dimension d no nonzero multiple of the row for e lies in the span of other support rows. -/
def Coloop (r d : Nat) (B : Graph) (e : Copy) : Prop :=
  ∀ es : List Edge, (∀ g, g ∈ es → other B e g.1 g.2) →
    Independent (d*r) (span (rows r lab es)) (row r lab (e.lo,e.hi))

/-- No edge identity of B gives a coloop at dimension d. -/
def Stuck (r d : Nat) (B : Graph) := ∀ e, B e → ¬ Coloop r d B e

/-- Every finite multiplicity in K of a pair represented in B is at most f plus three minus d. -/
def Eligible (f d : Nat) (K B : Graph) :=
  ∀ e m, B e → Copies K e m → m ≤ f+3-d

theorem Terminal.test (done : Terminal r f K) (he : K e) (copies : Copies K e m) :
    m ≤ f+1 ∧ Coloop r (f+3-m) K e := by
  have no := done e m he copies
  refine ⟨Nat.le_of_not_lt (fun lt => no (.inl lt)), ?_⟩
  intro es listed
  exact Classical.byContradiction (fun bad => no (.inr ⟨es, listed, bad⟩))

theorem Terminal.start (done : Terminal r f K) : Eligible f 2 K K := by
  intro e m he copies
  have le := (done.test he copies).1
  omega

theorem Terminal.no_loop (done : Terminal r f K) (cap : Cap K μ) (he : K e) :
    e.lo ≠ e.hi := by
  obtain ⟨_, copies, _⟩ := copies_at cap e
  have free := (done.test he copies).2 [] (by simp)
  obtain ⟨i, _, nz⟩ := free 1 _ (by omega) (closed_span _).zero
  intro eq
  apply nz
  simp [axpy, ParityProject.row, eq]

theorem other_sub (sub : Sub B K) {u v : Nat} (h : other B e u v) : other K e u v := by
  obtain ⟨ne, diff, c, hc, ends⟩ := h
  exact ⟨ne, diff, c, sub c hc, ends⟩

theorem Stuck.next (stuck : Stuck r d B) (done : Terminal r f K) (sub : Sub B K) :
    Eligible f (d+1) K B := by
  intro e m he copies
  have test := (done.test (sub e he) copies).2
  by_cases gt : d < f+3-m
  · omega
  apply False.elim
  apply stuck e he
  intro es listed a x ne wx
  obtain ⟨i, hi, nz⟩ := test es (fun g hg => other_sub sub (listed g hg)) a x ne wx
  exact ⟨i, Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right r (by omega)), nz⟩

/-! ## Representations of the support, in either orientation -/

/-- Each listed pair is joined by some edge identity in B. -/
def Supported (B : Graph) (es : List Edge) :=
  ∀ g, g ∈ es → ∃ c, B c ∧ Ends c g.1 g.2

/-- The list represents exactly the endpoint pairs of B, allowing either orientation. -/
structure Support (B : Graph) (es : List Edge) : Prop where
  /-- Every listed pair occurs in B. -/
  listed : Supported B es
  /-- The endpoints of every identity in B occur in the list in some order. -/
  full : ∀ c, B c → ∃ g, g ∈ es ∧ Ends c g.1 g.2

/-- Remove from B all identities with the same unordered endpoints as e. -/
def dropPair (B : Graph) (e : Copy) : Graph := fun c => B c ∧ ¬ Ends c e.lo e.hi

theorem Support.cons (tail : Support (dropPair B e) es) (he : B e) :
    Support B ((e.lo,e.hi) :: es) := by
  constructor
  · intro g hg
    rcases List.mem_cons.mp hg with h | h
    · subst g
      exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨c, hc, ends⟩ := tail.listed g h
      exact ⟨c, hc.1, ends⟩
  · intro c hc
    by_cases eq : Ends c e.lo e.hi
    · exact ⟨(e.lo,e.hi), by simp, eq⟩
    · obtain ⟨g, hg, ends⟩ := tail.full c ⟨hc, eq⟩
      exact ⟨g, List.mem_cons_of_mem _ hg, ends⟩

theorem Support.other_rows (tail : Support (dropPair B e) es)
    (done : Terminal r f K) (cap : Cap K μ) (sub : Sub B K) :
    ∀ g, g ∈ es → other B e g.1 g.2 := by
  intro g hg
  obtain ⟨c, ⟨hc, away⟩, ends⟩ := tail.listed g hg
  have ne := done.no_loop cap (sub c hc)
  refine ⟨?_, ?_, c, hc, ends⟩
  · unfold Ends at ends
    omega
  · unfold Ends at away ends ⊢
    omega

theorem axpy_mem {W : Space} {v : Row} (h : Closed W)
    (hv : W v) (hx : W x) (q : Int) : W (axpy v q x) := by
  have eq : cross q (-1) v x = axpy v q x := by
    funext i
    simp [cross, axpy]
  rw [← eq]
  exact h.cross_mem _ _ _ _ hv hx

theorem row_mem {g : Edge} (r : Nat) (hg : g ∈ es) :
    span (rows r lab es) (row r lab g) := by
  induction es with
  | nil => simp at hg
  | cons p es ih =>
    change adjoin (span (rows r lab es)) (row r lab p) (row r lab g)
    rcases List.mem_cons.mp hg with eq | mem
    · subst g
      refine ⟨1, _, (closed_span _).zero, ?_⟩
      funext i
      simp [axpy]
    · exact adjoin_old _ (ih mem)

theorem Support.row_of_ends (rep : Support B es) (r : Nat) (he : B e)
    {u v : Nat} (ends : Ends e u v) : span (rows r lab es) (row r lab (u,v)) := by
  obtain ⟨g, hg, same⟩ := rep.full e he
  have listed := row_mem r hg
  have orientations : (u = g.1 ∧ v = g.2) ∨ (u = g.2 ∧ v = g.1) := by
    unfold Ends at ends same
    omega
  rcases orientations with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact listed
  · have eq : row r lab (g.2,g.1) = axpy (row r lab g) (-1) (fun _ => 0) := by
      funext i
      rw [row_reverse]
      simp [axpy]
    rw [eq]
    exact axpy_mem (closed_span _) listed (closed_span _).zero _

theorem Support.lift (rep : Support B es) (listed : Supported B a)
    (hx : span (rows r lab a) x) : span (rows r lab es) x := by
  induction a generalizing x with
  | nil =>
    change x = fun _ => 0 at hx
    rw [hx]
    exact (closed_span _).zero
  | cons g a ih =>
    change adjoin (span (rows r lab a)) (row r lab g) x at hx
    obtain ⟨q, y, hy, rfl⟩ := hx
    obtain ⟨c, hc, ends⟩ := listed g (by simp)
    exact axpy_mem (closed_span _) (rep.row_of_ends r hc ends)
      (ih (fun p hp => listed p (List.mem_cons_of_mem _ hp)) hy) q

/-- An integer row combination vanishes in the first d blocks but not in some later block. -/
def Growth (r d : Nat) (es : List Edge) : Prop :=
  ∃ (k : Nat) (x : Row), span (rows r lab es) x ∧ (∀ i, i < d*r → x i = 0) ∧
    ∃ i, i < (d+k)*r ∧ x i ≠ 0

/-- The same integer combination vanishes now and is nonzero later.
Its spanning list may be reordered or reoriented by future peeling. -/
theorem Stuck.growth (stuck : Stuck r d B) (done : Terminal r f K)
    (sub : Sub B K) (cap : Cap K μ) (he : B e) (rep : Support B es) :
    Growth r d es := by
  obtain ⟨m, copies, _⟩ := copies_at cap e
  have late := (done.test (sub e he) copies).2
  have witness : ∃ a : List Edge, (∀ g, g ∈ a → other B e g.1 g.2) ∧
      Dependency r d lab a (e.lo,e.hi) := by
    apply Classical.byContradiction
    intro none
    apply stuck e he
    intro a listed
    exact Classical.byContradiction
      (fun bad => none ⟨a, listed, (dependency_iff _ _ _ _ _).mpr bad⟩)
  obtain ⟨a, listed, q, x, nz, hx, low⟩ := witness
  obtain ⟨i, hi, visible⟩ := late a (fun g hg => other_sub sub (listed g hg)) q x nz hx
  have old := rep.lift (a := a) (fun g hg => (listed g hg).2.2) hx
  have here := rep.row_of_ends r he (show Ends e e.lo e.hi from Or.inl ⟨rfl, rfl⟩)
  exact ⟨f+3-m, _, axpy_mem (closed_span _) here old q, low, i,
    Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right r (by omega)), visible⟩

/-! ## Removing the free rows without fixing future list order -/

/-- One peeling stage records a free layer, its cost and a remainder with no coloops. -/
structure Peeling (r f μ d : Nat) (B R : Graph) (a : List Edge) : Prop where
  /-- All remaining identities belong to B. -/
  sub : Sub R B
  /-- No remaining pair gives a coloop at dimension d. -/
  stuck : Stuck r d R
  /-- Adding the layer charge to any size bound for R gives a size bound for B. -/
  pay : ∀ j, AtMost R j → AtMost B (totalWeight f μ d * a.length + j)
  /-- Prepending a to any support list for R covers B and adds a free layer of rows. -/
  put : ∀ es, Support R es → Support B (a ++ es) ∧
    FreeLayer (d*r) (span (rows r lab es)) (rows r lab a)

theorem peel (done : Terminal r f K) (cap : Cap K μ) (sub : Sub B K)
    (eligible : Eligible f d K B) (small : AtMost B n) :
    ∃ R a, Peeling r f μ d B R a := by
  have halt (B : Graph) (stuck : Stuck r d B) : Peeling r f μ d B B [] := by
    refine ⟨fun _ h => h, stuck, ?_, ?_⟩
    · intro j h
      simpa using h
    · exact fun _ rep => ⟨rep, trivial⟩
  induction n generalizing B with
  | zero =>
    obtain ⟨_, bound, _⟩ := small
    exact ⟨B, [], halt B (fun c h => False.elim (Nat.not_lt_zero _ (bound c h)))⟩
  | succ n ih =>
    by_cases choose : ∃ e, B e ∧ Coloop r d B e
    · obtain ⟨e, he, free⟩ := choose
      have tail : Sub (dropPair B e) B := fun _ h => h.1
      have rest : AtMost (dropPair B e) n := by
        have erased : AtMost (fun c => B c ∧ c ≠ e) n := small.erase he
        refine sub_slots erased ?_
        intro c hc
        refine ⟨hc.1, ?_⟩
        intro eq
        subst c
        exact hc.2 (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨R, a, step⟩ := ih (B := dropPair B e) (fun c h => sub c h.1)
        (fun c m h => eligible c m h.1) rest
      refine ⟨R, (e.lo,e.hi) :: a, fun c h => tail c (step.sub c h), step.stuck, ?_, ?_⟩
      · intro j hj
        obtain ⟨m, copies, bound⟩ := copies_at cap e
        have room := eligible _ _ he copies
        have charge : AtMost (fun c => K c ∧ Ends c e.lo e.hi) (totalWeight f μ d) := by
          obtain ⟨ds, _, len, mem⟩ := copies
          exact slots_of_list mem (by unfold totalWeight; omega)
        have both : AtMost B (totalWeight f μ d + (totalWeight f μ d*a.length+j)) := by
          refine slots_both charge (step.pay j hj) ?_
          intro c hc
          by_cases same : Ends c e.lo e.hi
          · exact Or.inl ⟨sub c hc, same⟩
          · exact Or.inr ⟨hc, same⟩
        rw [List.length_cons, Nat.mul_succ, Nat.add_comm (totalWeight f μ d*a.length),
          Nat.add_assoc]
        exact both
      · intro es rep
        obtain ⟨listed, tailFree⟩ := step.put es rep
        refine ⟨listed.cons he, ?_⟩
        have first := free (a ++ es) (listed.other_rows done cap sub)
        have eq : span (rows r lab (a ++ es)) =
            addRows (span (rows r lab es)) (rows r lab a) := by
          unfold rows
          rw [List.map_append, span_append]
        rw [eq] at first
        exact ⟨first, tailFree⟩
    · exact ⟨B, [], halt B (fun c h col => choose ⟨c, h, col⟩)⟩

/-! ## Building all layers, including empty intermediate layers -/

/-- A list of endpoint pairs for each dimension. -/
abbrev Levels := Nat → List Edge

/-- The charge at level i is the layer size times the multiplicity weight at i. -/
def bill (f μ : Nat) (A : Levels) (i : Nat) := totalWeight f μ i * (A i).length

/-- A decomposition into free layers with growth witnesses and a total size bound. -/
structure Plan (r f μ d n : Nat) (B : Graph) (H A : Levels) : Prop where
  /-- The initial list at dimension d represents exactly the support of B. -/
  base : Support B (H d)
  /-- Every pair in every list of H is supported by B. -/
  valid : ∀ i, Supported B (H i)
  /-- Each list in the specified range splits into its layer followed by the next list. -/
  partition : ∀ i, d ≤ i → i ≤ d+n → H i = A i ++ H (i+1)
  /-- At each stage the layer rows are free over the span of the next list at that dimension. -/
  free : ∀ i, d ≤ i → i ≤ d+n →
    FreeLayer (i*r) (span (rows r lab (H (i+1)))) (rows r lab (A i))
  /-- At each nonfinal stage a combination of remaining rows vanishes now but is nonzero later. -/
  later : ∀ i, d ≤ i → i < d+n → Growth r i (H (i+1))
  /-- The sum of the layer charges bounds the number of identities in B. -/
  spent : AtMost B (segment (bill f μ A) d n)

/-- Replace the list at dimension d by a and leave every other list unchanged. -/
def push (d : Nat) (a : List Edge) (A : Levels) : Levels :=
  fun i => if i = d then a else A i

variable {H A : Levels}

theorem push_at (d : Nat) (a : List Edge) (A : Levels) : push d a A d = a := by
  simp [push]

theorem push_after {i : Nat} (lt : d < i) (a : List Edge) (A : Levels) :
    push d a A i = A i := by
  simp [push, show i ≠ d by omega]

theorem push_segment (d f μ : Nat) (a : List Edge) (A : Levels)
    (i n : Nat) (lt : d < i) :
    segment (bill f μ (push d a A)) i n = segment (bill f μ A) i n := by
  induction n generalizing i with
  | zero =>
    change totalWeight f μ i * (push d a A i).length = totalWeight f μ i * (A i).length
    rw [push_after lt]
  | succ n ih =>
    have here : bill f μ (push d a A) i = bill f μ A i := by
      unfold bill
      rw [push_after lt]
    rw [segment, segment, here, ih (i+1) (by omega)]

theorem Peeling.finish (step : Peeling r f μ d B R a) (empty : ∀ e, ¬ R e) :
    ∃ H A, Plan r f μ d 0 B H A := by
  have none : Support R [] :=
    ⟨fun _ h => False.elim (by simp at h), fun e he => False.elim (empty e he)⟩
  obtain ⟨full, free⟩ := step.put [] none
  rw [List.append_nil] at full
  let H := push d a (fun _ => [])
  have same : H d = a := push_at _ _ _
  have after : H (d+1) = [] := push_after (d := d) (i := d+1) (by omega) a (fun _ => [])
  refine ⟨H, H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same]
    exact full
  · intro i
    by_cases eq : i = d
    · rw [eq, same]
      exact full.listed
    · have no : H i = [] := by simp [H, push, eq]
      rw [no]
      exact fun _ h => False.elim (by simp at h)
  · intro i lo hi
    rw [show i = d by omega, after, List.append_nil]
  · intro i lo hi
    rw [show i = d by omega, after, same]
    exact free
  · intro i lo hi
    omega
  · change AtMost B (totalWeight f μ d * (H d).length)
    rw [same]
    exact step.pay 0 (slots_empty empty)

theorem Peeling.join (step : Peeling r f μ d B R a) (tail : Plan r f μ (d+1) n R H A)
    (growth : Growth r d (H (d+1))) :
    Plan r f μ d (n+1) B (push d (a ++ H (d+1)) H) (push d a A) := by
  obtain ⟨full, firstFree⟩ := step.put _ tail.base
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [push_at]
    exact full
  · intro i
    by_cases eq : i = d
    · rw [eq, push_at]
      exact full.listed
    · have no : push d (a ++ H (d+1)) H i = H i := by simp [push, eq]
      rw [no]
      intro g hg
      obtain ⟨c, hc, ends⟩ := tail.valid i g hg
      exact ⟨c, step.sub c hc, ends⟩
  · intro i lo hi
    rw [push_after (show d < i+1 by omega)]
    by_cases eq : i = d
    · rw [eq, push_at, push_at]
    · have lt : d < i := by omega
      rw [push_after lt, push_after lt]
      exact tail.partition _ lt (by omega)
  · intro i lo hi
    rw [push_after (show d < i+1 by omega)]
    by_cases eq : i = d
    · rw [eq, push_at]
      exact firstFree
    · have lt : d < i := by omega
      rw [push_after lt]
      exact tail.free _ lt (by omega)
  · intro i lo hi
    rw [push_after (show d < i+1 by omega)]
    by_cases eq : i = d
    · rw [eq]
      exact growth
    · exact tail.later _ (by omega) (by omega)
  · rw [segment, push_segment d f μ a A (d+1) n (by omega)]
    have charge : bill f μ (push d a A) d = totalWeight f μ d * a.length := by
      unfold bill
      rw [push_at]
    rw [charge]
    exact step.pay _ tail.spent

/-- The fuel is f+3-d, one more than the number of possible later
layers. The zero case is excluded by a positive remaining capacity. -/
theorem build (done : Terminal r f K) (cap : Cap K μ) (finite : AtMost K k)
    (sub : Sub B K) (eligible : Eligible f d K B)
    (room : d ≤ f+2) (fuel : d+n = f+3) :
    ∃ n' H A, d+n' ≤ f+2 ∧ Plan r f μ d n' B H A := by
  induction n generalizing d B with
  | zero => omega
  | succ n ih =>
    obtain ⟨R, a, step⟩ := peel done cap sub eligible (sub_slots finite sub)
    by_cases nonempty : ∃ e, R e
    · obtain ⟨e, he⟩ := nonempty
      have subR : Sub R K := fun c hc => sub c (step.sub c hc)
      have ready := step.stuck.next done subR
      have nextRoom : d+1 ≤ f+2 := by
        obtain ⟨m, copies, _⟩ := copies_at cap e
        have pos := copies.positive (subR _ he)
        have bound := ready _ _ he copies
        omega
      obtain ⟨j, H, A, hi, tail⟩ := ih (d := d+1) (B := R) subR ready nextRoom (by omega)
      have growth := step.stuck.growth done subR cap he tail.base
      exact ⟨j+1, _, _, by omega, step.join tail growth⟩
    · obtain ⟨H, A, plan⟩ := step.finish (fun e he => nonempty ⟨e, he⟩)
      exact ⟨0, H, A, room, plan⟩

theorem support_layers (done : Terminal r f K) (cap : Cap K μ) (finite : AtMost K k) :
    ∃ n H A, 2+n ≤ f+2 ∧ Plan r f μ 2 n K H A :=
  build (n := f+1) done cap finite (fun _ h => h) done.start (by omega) (by omega)

/-! ## RowData from the actual integer rows -/

/-- Both endpoints of every listed pair are below r. -/
def BoundedRows (r : Nat) (es : List Edge) := ∀ g, g ∈ es → g.1 < r ∧ g.2 < r

theorem Supported.bounded (listed : Supported B es) (bounds : Bounded r B) :
    BoundedRows r es := by
  intro g hg
  obtain ⟨c, hc, ends⟩ := listed g hg
  have inside := bounds c hc
  unfold Ends at ends
  omega

theorem first_zero (bounds : BoundedRows r es) (hx : span (rows r lab es) x) :
    isum x r = 0 := by
  have eq := test_span (A := fun _ => 1) (B := fun _ => 0) hx
    (fun g h => ⟨(bounds _ h).1, (bounds _ h).2, by simp [AffEq]⟩)
  have identity : entry r (fun _ => 1) (fun _ => 0) x = x := by
    funext i
    simp [entry]
  simpa only [test, identity] using eq

theorem lower_span (hr : 0 < r) (z : Nat) (hx : span (rows r lab es) x) :
    span (rows r lab es) (lower r lab z x) := by
  induction es generalizing x with
  | nil =>
    change x = fun _ => 0 at hx
    change lower r lab z x = fun _ => 0
    rw [hx]
    funext i
    simp [lower]
  | cons g es ih =>
    change adjoin (span (rows r lab es)) (row r lab g) x at hx
    obtain ⟨q, y, hy, rfl⟩ := hx
    rw [lower_edge hr]
    exact ⟨_, _, ih hy, rfl⟩

/-- The two lowerings with labels one and two give (t_u-1)x and
(t_u-2)x in the first possibly nonzero block. Their difference gives x,
and twice the first minus the second gives t_u*x. -/
theorem lift_blocks (hr : 0 < r) (hx : span (rows r lab es) x)
    (low : ∀ i, i < (d+1)*r → x i = 0) :
    ∃ y z, span (rows r lab es) y ∧ span (rows r lab es) z ∧
      (∀ i, i < d*r → y i = 0) ∧ (∀ i, i < d*r → z i = 0) ∧
      (∀ u, u < r → y (d*r+u) = x ((d+1)*r+u)) ∧
      (∀ u, u < r → z (d*r+u) = lab u*x ((d+1)*r+u)) := by
  let L := fun i => lower r lab i x
  have first := lower_span hr 0 hx
  have second := lower_span hr 1 hx
  have early (z i : Nat) (hi : i < d*r) : L z i = 0 :=
    lower_zero (t := lab) (z := z) low i hi
  have cell (z u : Nat) (hu : u < r) :
      L z (d*r+u) = (lab u-lab z)*x ((d+1)*r+u) := by
    have rem : (d*r+u)%r = u := by
      rw [Nat.add_comm, Nat.mul_comm d r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    have eq : r+(d*r+u) = (d+1)*r+u := by rw [Nat.add_mul, Nat.one_mul]; omega
    have bound : d*r+u < (d+1)*r := by rw [Nat.add_mul, Nat.one_mul]; omega
    unfold L lower
    rw [rem, low _ bound, eq, Int.mul_zero, Int.sub_zero]
  have one : lab 0 = 1 := rfl
  have two : lab 1 = 1+1 := rfl
  refine ⟨cross 1 1 (L 0) (L 1), cross (1+1) 1 (L 0) (L 1),
    (closed_span _).cross_mem _ _ _ _ first second,
    (closed_span _).cross_mem _ _ _ _ first second, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [cross, early 0 i hi, early 1 i hi]
  · intro i hi
    simp [cross, early 0 i hi, early 1 i hi]
  · intro u hu
    simp only [cross, cell 0 u hu, cell 1 u hu, one, two, Int.sub_mul,
      Int.add_mul, Int.one_mul]
    omega
  · intro u hu
    simp only [cross, cell 0 u hu, cell 1 u hu, one, two, Int.sub_mul,
      Int.add_mul, Int.one_mul]
    omega

theorem isum_congr {x y : Row} (eq : ∀ i, i < n → x i = y i) : isum x n = isum y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [isum, isum, ih (fun i hi => eq i (by omega)), eq n (by omega)]

theorem block_zero (hr : 0 < r) (bounds : BoundedRows r es)
    (hx : span (rows r lab es) x) (low : ∀ i, i < d*r → x i = 0) :
    isum (fun u => x (d*r+u)) r = 0 := by
  induction d generalizing x with
  | zero => simpa using first_zero bounds hx
  | succ d ih =>
    obtain ⟨y, _, hy, _, early, _, same, _⟩ := lift_blocks hr hx low
    exact (isum_congr (x := fun u => y (d*r+u))
      (y := fun u => x ((d+1)*r+u)) same).symm.trans (ih hy early)

theorem row_transfers (hr : 0 < r) (bounds : BoundedRows r es) :
    Transfers (span (rows r lab es)) r lab := by
  refine ⟨fun u j _ _ ne eq => ne (lab_injective u j eq), ?_, ?_⟩
  · exact fun _ _ hx low => lift_blocks hr hx low
  · exact fun _ _ hx low => block_zero hr bounds hx low

theorem row_moments (hr : 2 ≤ r) (bounds : BoundedRows r es) :
    Moments r (span (rows r lab es)) lab := by
  refine ⟨hr, ?_, fun _ hx => first_zero bounds hx, ?_⟩
  · intro eq
    have diff := lab_injective _ _ eq
    omega
  · intro x hx low
    obtain ⟨y, z, hy, hz, _, _, same, weighted⟩ :=
      lift_blocks (d := 0) (by omega) hx (by simpa using low)
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at same weighted
    exact ⟨(isum_congr (x := y) (y := fun i => x (r+i)) same).symm.trans
        (first_zero bounds hy),
      (isum_congr (x := z) (y := fun i => lab i*x (r+i)) weighted).symm.trans
        (first_zero bounds hz)⟩

/-- Form the integer rows for the endpoint pairs at level i using the fixed labels. -/
def rowLists (r : Nat) (H : Levels) (i : Nat) := rows r lab (H i)

theorem Plan.data (plan : Plan r f μ 2 n K H A) (hr : 2 ≤ r) (bounds : Bounded r K) :
    RowData r n lab (rowLists r H) (rowLists r A) := by
  refine ⟨fun i => row_transfers (by omega) ((plan.valid i).bounded bounds),
    row_moments hr ((plan.valid 2).bounded bounds), ?_, plan.free, plan.later⟩
  intro i lo hi
  unfold rowLists rows
  rw [plan.partition i lo hi, List.map_append]

/-! ## The top dimension is bounded by r -/

private theorem count_le (p : Nat → Prop) (n : Nat) : count p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have small : mark (p n) ≤ 1 := by
      by_cases h : p n <;> simp [mark, h]
    rw [count]
    omega

theorem trace_ceiling (tr : Trace) (i : Nat) (positive : 0 < tr.delta (i+1)) :
    tr.delta (i+1)+i ≤ tr.delta 1 := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have drop := tr.drop (i+1) (by omega) positive
    have prev := ih (by omega)
    omega

theorem Growth.before_order (growth : Growth r d es)
    (tr : Transfers (span (rows r lab es)) r lab) : d < r := by
  let W := span (rows r lab es)
  let data := rowTrace W r (tr.image (closed_span _))
  obtain ⟨j, x, hx, low, visible⟩ := growth
  have inc : data.rho d < data.rho (d+j) := rank_growth hx low visible
  have pos := data.next_pos (d := d) ⟨j, inc⟩
  have cap : data.delta 1 ≤ r := count_le (pivot (images W r 1)) r
  have chain := trace_ceiling data d pos
  omega

theorem Plan.top (plan : Plan r f μ 2 n K H A) (hr : 2 ≤ r) (bounds : Bounded r K) :
    2+n ≤ r := by
  cases n with
  | zero => exact hr
  | succ j =>
    have growth := plan.later (2+j) (by omega) (by omega)
    have ceiling := growth.before_order
      (row_transfers (by omega) ((plan.valid (2+j+1)).bounded bounds))
    omega

theorem Plan.bound (plan : Plan r f μ 2 n K H A) (hr : 2 ≤ r)
    (bounds : Bounded r K) (fuel : 2+n ≤ f+2) :
    segment (bill f μ A) 2 n ≤ optimum r (f+2) (totalWeight f μ) := by
  have top := plan.top hr bounds
  refine (plan.data hr bounds).bound (by omega) (totalWeight f μ) (bill f μ A) ?_
  intro i _ _
  simp [bill, rowLists, rows]

/-! ## A certificate and the exact worst-case bound -/

theorem weaken {P : Graph} (slots : AtMost P n) (le : n ≤ m) : AtMost P m := by
  obtain ⟨key, bound, inj⟩ := slots
  exact ⟨key, fun c hc => Nat.lt_of_lt_of_le (bound c hc) le, inj⟩

theorem Terminal.bound (done : Terminal r f K) (bounds : Bounded r K)
    (cap : Cap K μ) (small : AtMost K k) : AtMost K (ParitySharp.value r f μ) := by
  by_cases hr : 2 ≤ r
  · obtain ⟨n, H, A, fuel, plan⟩ := support_layers done cap small
    exact weaken plan.spent (plan.bound hr bounds fuel)
  · refine weaken (slots_empty ?_) (Nat.zero_le _)
    intro e he
    have inside := bounds e he
    have ne := done.no_loop cap he
    omega

/-- A finite deletion history and an actual distinct output list. Input
identities need not be ordered, simple, loopless, or connected. -/
theorem output (f : Nat) (bounds : Bounded r G) (cap : Cap G μ) (small : AtMost G n) :
    ∃ K, Deletions r f G K ∧ Terminal r f K ∧ Certificate r f G K ∧
      ∃ out : List Copy, out.Nodup ∧ (∀ e, e ∈ out ↔ K e) ∧
        out.length ≤ ParitySharp.value r f μ := by
  obtain ⟨K, path, done, finite⟩ := terminate (r := r) (f := f) .start small
  have cert := path.certificate bounds
  have counted := done.bound (fun c hc => bounds c (cert.sub c hc))
    (cap_sub cap cert.sub) finite
  exact ⟨K, path, done, cert, slots_list counted⟩

theorem listed_output (f : Nat) (input : List Copy)
    (bounds : ∀ c, c ∈ input → c.lo < r ∧ c.hi < r)
    (cap : ∀ u v, AtMost (fun c => c ∈ input ∧ Ends c u v) μ) :
    ∃ out : List Copy, out.Nodup ∧
      Deletions r f (fun c => c ∈ input) (fun c => c ∈ out) ∧
      Terminal r f (fun c => c ∈ out) ∧
      Certificate r f (fun c => c ∈ input) (fun c => c ∈ out) ∧
      out.length ≤ ParitySharp.value r f μ := by
  obtain ⟨K, path, done, cert, out, nd, mem, le⟩ :=
    output (G := fun c => c ∈ input) f bounds cap (list_slots input)
  have eq : (fun c => c ∈ out) = K := funext fun c => propext (mem c)
  exact ⟨out, nd, eq.symm ▸ path, eq.symm ▸ done, eq.symm ▸ cert, le⟩

/-- A chronological witness. The test for the last identity is performed
on the graph reached after the earlier entries of the list. -/
inductive Replay (r f : Nat) (G : Graph) : List Copy → Graph → Prop where
  /-- The empty deletion history leaves the input graph unchanged. -/
  | start : Replay r f G [] G
  /-- Append the deletion of an identity that passes the test in the current graph. -/
  | remove {ds : List Copy} {K : Graph} {e : Copy} {m : Nat}
      (before : Replay r f G ds K) (present : K e) (copies : Copies K e m)
      (criterion : Removable r f m K e) : Replay r f G (ds ++ [e]) (eraseId K e)

theorem chronological (path : Deletions r f G K) :
    ∃ ds, Replay r f G ds K ∧ ds.Nodup ∧ (∀ c, c ∈ ds → G c) ∧
      (∀ c, K c ↔ G c ∧ c ∉ ds) := by
  induction path with
  | start => exact ⟨[], .start, by simp, by simp, by simp⟩
  | @remove B e m _ present copies criterion ih =>
    obtain ⟨ds, before, nd, sub, mem⟩ := ih
    obtain ⟨he, fresh⟩ := (mem e).mp present
    refine ⟨ds ++ [e], .remove before present copies criterion,
      Network.nodup_last.mpr ⟨nd, fresh⟩, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with old | last
      · exact sub _ old
      · exact (List.mem_singleton.mp last).symm ▸ he
    · intro c
      rw [eraseId, mem, List.mem_append, List.mem_singleton]
      exact ⟨fun h => ⟨h.1.1, fun bad => bad.elim h.1.2 h.2⟩,
        fun h => ⟨⟨h.1, fun bad => h.2 (.inl bad)⟩, fun eq => h.2 (.inr eq)⟩⟩

theorem listed_run (f : Nat) (input : List Copy)
    (bounds : ∀ c, c ∈ input → c.lo < r ∧ c.hi < r)
    (cap : ∀ u v, AtMost (fun c => c ∈ input ∧ Ends c u v) μ) :
    ∃ (ds out : List Copy), (ds ++ out).Nodup ∧
      (∀ c, c ∈ ds ++ out ↔ c ∈ input) ∧ ds.length + out.length ≤ input.length ∧
      Replay r f (fun c => c ∈ input) ds (fun c => c ∈ out) ∧
      Terminal r f (fun c => c ∈ out) ∧
      Certificate r f (fun c => c ∈ input) (fun c => c ∈ out) ∧
      out.length ≤ ParitySharp.value r f μ := by
  obtain ⟨out, nd, path, done, cert, size⟩ := listed_output f input bounds cap
  obtain ⟨ds, run, clean, sub, mem⟩ := chronological path
  have both : (ds ++ out).Nodup := by
    refine List.nodup_append.mpr ⟨clean, nd, ?_⟩
    intro x hx y hy eq
    exact ((mem y).mp hy).2 (eq ▸ hx)
  have cover (c : Copy) : c ∈ ds ++ out ↔ c ∈ input := by
    rw [List.mem_append]
    constructor
    · exact fun h => h.elim (sub c) (cert.sub c)
    · intro h
      by_cases hit : c ∈ ds
      · exact Or.inl hit
      · exact Or.inr ((mem c).mpr ⟨h, hit⟩)
  have subset : ds ++ out ⊆ input := by
    intro c hc
    exact (cover c).mp hc
  refine ⟨ds, out, both, cover, ?_, run, done, cert, size⟩
  rw [← List.length_append]
  exact both.length_le_of_subset subset

theorem fits (bounds : Bounded r G) (cap : Cap G μ) (small : AtMost G n)
    (le : ParitySharp.value r f μ ≤ k) : ParitySharp.Fits r f G k := by
  obtain ⟨K, _, _, cert, out, _, mem, len⟩ := output f bounds cap small
  exact ⟨K, cert, out, mem, Nat.le_trans len le⟩

theorem uniform_iff (r f k : Nat) (positive : 0 < μ) :
    (∀ (G : Graph) (cs : List Copy), (∀ c, c ∈ cs ↔ G c) →
      Bounded r G → Cap G μ → ParitySharp.Fits r f G k) ↔ ParitySharp.value r f μ ≤ k := by
  constructor
  · intro all
    obtain ⟨G, cs, actual, exactSize⟩ := ParitySharp.sharp r f positive
    apply (exactSize k).mp
    refine all G cs actual.listed ?_ actual.cap
    intro c hc
    obtain ⟨lo, hi⟩ := actual.endpoints c hc
    exact ⟨Nat.lt_trans lo hi, hi⟩
  · intro le G cs listed bounds cap
    exact fits bounds cap (slots_of_list listed (Nat.le_refl _)) le

/-! ## Forward paths on arbitrary types of vertices and identities -/

variable {V E : Type}

theorem encoded_cap (M : Network V E r)
    (cap : ∀ u v, AtMost (fun e => M.Meets e u v) μ) : Cap M.input μ := by
  intro x y
  by_cases used : ∃ c, M.input c ∧ Ends c x y
  · obtain ⟨c, hc, ends⟩ := used
    have inside := input_bounds M c hc
    unfold Ends at ends
    obtain ⟨u, hu⟩ := M.onto x (by omega)
    obtain ⟨v, hv⟩ := M.onto y (by omega)
    refine sub_slots (slots_image M.code (cap u v)) ?_
    rintro _ ⟨⟨e, _, rfl⟩, hit⟩
    refine ⟨e, (M.ends_iff e u v).mp ?_, rfl⟩
    rw [hu, hv]
    exact hit
  · exact weaken (slots_empty (fun c hc => used ⟨c, hc⟩)) (Nat.zero_le μ)

theorem network_fits (M : Network V E r)
    (cap : ∀ u v, AtMost (fun e => M.Meets e u v) μ)
    (le : ParitySharp.value r f μ ≤ k) : M.Fits f k := by
  obtain ⟨n, small⟩ := M.finite
  exact (M.fits_iff f k).mpr
    (fits (input_bounds M) (encoded_cap M cap) (slots_image M.code small) le)

theorem network_uniform_iff (r f k : Nat) (positive : 0 < μ) :
    (∀ (V E : Type) (M : Network V E r),
      (∀ u v, AtMost (fun e => M.Meets e u v) μ) → M.Fits f k) ↔
        ParitySharp.value r f μ ≤ k := by
  constructor
  · intro all
    obtain ⟨G, cs, actual, _⟩ := ParitySharp.sharp r f positive
    obtain ⟨M, _, attains⟩ := Network.transfer actual.endpoints actual.cap actual.short
      actual.nodup actual.listed actual.length_eq actual.full
    exact (attains.threshold k).mp (all _ _ M attains.cap)
  · exact fun le _ _ M cap => network_fits M cap le

theorem network_simple_iff (r f k : Nat) :
    (∀ (V E : Type) (M : Network V E r),
      (∀ u v, AtMost (fun e => M.Meets e u v) 1) → M.Fits f k) ↔
        volume r (min (f+2) r) ≤ k := by
  simpa only [ParitySharp.value, simple_value] using
    network_uniform_iff r f k (μ := 1) (by omega)

theorem uncapped_le (r f μ : Nat) :
    ParitySharp.value r f μ ≤ optimum r (f+2) (fun i => f+3-i) := by
  by_cases small : min (f+2) r < 2
  · unfold ParitySharp.value
    rw [optimum_empty _ small]
    exact Nat.zero_le _
  let g := fun i => totalWeight f μ i * volume r i
  have large : 2 ≤ min (f+2) r := by omega
  obtain ⟨i, lo, hi, eq⟩ := peak_attained g large
  change peak g (min (f+2) r) ≤ _
  rw [eq]
  have wt : totalWeight f μ i ≤ f+3-i := by unfold totalWeight; omega
  exact Nat.le_trans (Nat.mul_le_mul_right (volume r i) wt)
    (le_peak (fun d => (f+3-d)*volume r d) lo hi)

theorem network_uncapped_iff (r f k : Nat) :
    (∀ (V E : Type) (M : Network V E r), M.Fits f k) ↔
      optimum r (f+2) (fun i => f+3-i) ≤ k := by
  constructor
  · intro all
    rw [← ParitySharp.uncapped_value]
    exact (network_uniform_iff r f k (μ := f+1) (by omega)).mp
      (fun V E M _ => all V E M)
  · intro le V E M
    obtain ⟨n, finite⟩ := M.finite
    exact network_fits M (fun _ _ => sub_slots finite (fun _ _ => trivial))
      (Nat.le_trans (uncapped_le r f n) le)

end ParityGreedy
end
