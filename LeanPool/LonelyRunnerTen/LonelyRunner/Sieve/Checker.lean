/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

@[expose] public section

namespace LonelyRunner.Sieve567

/-- Folded class of a natural number modulo `q`. -/
def clsN (q n : Nat) : Nat := min (n % q) (q - n % q)

/-- `x` is bad at time `T` (modulo `q`, `K` speeds). -/
def isBad (K q x T : Nat) : Bool := decide ((K + 1) * clsN q (T * x) < q)

/-- Accumulates times at which the specified coordinate fails separation. -/
def badMaskAux (K q x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | T + 1, acc => badMaskAux K q x T (if isBad K q x (T + 1) then acc ||| (1 <<< (T + 1)) else acc)

/-- Bitmask of the folded times `1 ≤ T ≤ (q-1)/2` at which the class `x` is bad. -/
def badMask (K q x : Nat) : Nat := badMaskAux K q x ((q - 1) / 2) 0

/-- Pack a list of digits in base `M` (head = lowest digit). -/
def packList (M : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => a + M * packList M l

/-- Digit `i` of `pk` in base `M`. -/
def look (pk M i : Nat) : Nat := pk / M ^ i % M

/-- Bitmask of a list of naturals. -/
def maskOf : List Nat → Nat
  | [] => 0
  | x :: xs => maskOf xs ||| (1 <<< x)

/-- One step of a 4-plane binary counter with sticky overflow plane. -/
def cstep (C : Nat) : Nat × Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat × Nat
  | (b0, b1, b2, b3, ov) =>
    (b0 ^^^ C, b1 ^^^ (b0 &&& C), b2 ^^^ (b1 &&& (b0 &&& C)),
      b3 ^^^ (b2 &&& (b1 &&& (b0 &&& C))), ov ||| (b3 &&& (b2 &&& (b1 &&& (b0 &&& C)))))

/-- Initial counter state: every bit of `allX` starts at `15 - k`. -/
def cinit (k allX : Nat) : Nat × Nat × Nat × Nat × Nat :=
 (if Nat.testBit (15 - k) 0 then allX else 0, if Nat.testBit (15 - k) 1 then allX else 0,
   if Nat.testBit (15 - k) 2 then allX else 0, if Nat.testBit (15 - k) 3 then allX else 0, 0)

/-- Run the counter over the list `W` of times; fails unless each time is uncovered and new. -/
def pruneW (pk M unc : Nat) : List Nat → Nat → Nat × Nat × Nat × Nat × Nat → Option (Nat × Nat × Nat × Nat × Nat)
  | [], _, st => some st
  | T :: Ts, wm, st =>
    if Nat.testBit unc T && !Nat.testBit wm T then
      pruneW pk M unc Ts (wm ||| (1 <<< T)) (cstep (look pk M T) st)
    else none

/-- Dyadic lifting trees: `even` closes a level `≥ 1` vector with all coordinates even, `odd1 j0`
one whose coordinates other than `j0` are all even (at most one odd speed contradicts the weighted
shift lemma, `sum_cost_ge_of_counterexample` with `d = 2`); `br Ts kids`
refutes every lift `δ ∈ {0,1}^K` to the next level by one of the witness times `Ts`, except the
lifts listed in `kids` (lift index, subtree). -/
inductive DT where
  | even : DT
  | odd1 : Nat → DT
  | br : List Nat → List (Nat × DT) → DT

/-- Certificates. -/
inductive Cert where
  | z : Cert
  | g : Nat → Nat → Cert
  | p : Nat → List Nat → Cert
  | b : Nat → List (Nat × Cert) → Cert
  | d : DT → Cert
  | s : List DT → Cert

/-- `O_j`: bitmask of the lift indices `δ < 2^K` with bit `j` set. -/
def patO (K j : Nat) : Nat :=
 (List.range (2 ^ K)).foldl (fun acc δ => if Nat.testBit δ j then acc ||| (1 <<< δ) else acc) 0

/-- Child residues: coordinate `j` gets `+ N` iff bit `j` of `δ` is set. -/
def childOf : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | a :: ws, N, δ => (a + N * (δ % 2)) :: childOf ws N (δ / 2)

/-- Bitmask of the lifts `δ` for which `T` is a witness at modulus `N' = 2N`
(coordinate `j` of the lift is `w_j` or `w_j + N`). -/
def maskT (K N T allD : Nat) : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | a :: ws, j, acc =>
    maskT K N T allD ws (j + 1)
      (acc &&& ((if isBad K (2 * N) a T then 0 else allD ^^^ patO K j) |||
                (if isBad K (2 * N) (a + N) T then 0 else patO K j)))

/-- Collects the dyadic child indices into a bit mask. -/
def orKids : List (Nat × DT) → Nat → Nat
  | [], om => om
  | (δ, _) :: r, om => orKids r (om ||| (1 <<< δ))

/-- The dyadic lifting check (fuel-bounded). -/
def dchk (K q : Nat) : Nat → Nat → List Nat → DT → Bool
  | 0, _, _, _ => false
  | _ + 1, e, w, .even => decide (1 ≤ e) && w.all (fun a => a % 2 == 0)
  | _ + 1, e, w, .odd1 j0 =>
    decide (1 ≤ e) && (List.range w.length).all (fun j => j == j0 || w.getD j 0 % 2 == 0)
  | f + 1, e, w, .br Ts kids =>
    let N := 2 ^ e * q
    let allD := 2 ^ (2 ^ K) - 1
    ((Ts.foldl (fun acc T => acc ||| maskT K N T allD w 0 allD) 0 ||| orKids kids 0) &&& allD
      == allD) &&
    kids.all (fun p => decide (p.1 < 2 ^ K) && dchk K q f (e + 1) (childOf w N p.1) p.2)

/-- Collects the residue branch indices into a bit mask. -/
def orXs : List (Nat × Cert) → Nat → Nat
  | [], om => om
  | (x, _) :: r, om => orXs r (om ||| (1 <<< x))

/-- Checks successive residue branches while extending the forbidden-class mask. -/
def loopX (step : Nat → Nat → Cert → Bool) : List (Nat × Cert) → Nat → Bool
  | [], _ => true
  | (x, c) :: xs, forb => step x forb c && loopX step xs (forb ||| (1 <<< x))

/-- Leaf check: `P` is the class set of `u • orbit`. -/
def goodChk (K q : Nat) (orbits : List (List Nat)) (P : List Nat) (o u : Nat) : Bool :=
  P.length == K && (orbits.getD o []).length == K && decide P.Nodup &&
    maskOf P == maskOf ((orbits.getD o []).map (fun j => clsN q (u * j)))

/-- Checks whether the certificate bound permits pruning the current branch. -/
def pruneOk (r k allX forb : Nat) (W : List Nat) : Option (Nat × Nat × Nat × Nat × Nat) → Bool
  | none => false
  | some (_, _, _, _, ov) =>
    decide (k ≤ 15) && decide ((r + 1) * k < W.length) && (ov &&& (allX ^^^ (allX &&& forb))) == 0

/-- A `(K-1)`-class cover `P`: one dyadic tree for every completion class `x = 1, 2, ...`. -/
def checkS (K q : Nat) (P : List Nat) : Nat → List DT → Bool
  | _, [] => true
  | x, t :: ts => dchk K q 16 0 (P ++ [x]) t && checkS K q P (x + 1) ts

/-- Leaf check: an orbit leaf, a dyadic lifting tree, or a short cover with all completions. -/
def leafChk (K q : Nat) (orbits : List (List Nat)) : List Nat → Cert → Bool
  | P, .g o u => goodChk K q orbits P o u
  | P, .d t => P.length == K && decide P.Nodup && dchk K q 16 0 P t
  | P, .s ts => P.length + 1 == K && decide P.Nodup && ts.length == (q - 1) / 2 && checkS K q P 1 ts
  | _, _ => false

/-- The certificate-guided covering search. -/
def dfs (leafOk : List Nat → Cert → Bool) (pk M full : Nat) :
    Nat → List Nat → Nat → Nat → Cert → Bool
  | rem, P, mask, forb, ct =>
    if mask &&& full == full then leafOk P ct
    else
      match rem with
      | 0 => true
      | r + 1 =>
        let unc := full ^^^ (mask &&& full)
        match ct with
        | .p k W => pruneOk r k full forb W (pruneW pk M unc W 0 (cinit k full))
        | .b t kids =>
          Nat.testBit unc t &&
            ((look pk M t ^^^ (look pk M t &&& forb)) &&& orXs kids 0 ==
              (look pk M t ^^^ (look pk M t &&& forb))) &&
            loopX (fun x f c' => dfs leafOk pk M full r (x :: P) (mask ||| look pk M x) f c')
              kids forb
        | _ => false

/-- Full check for one prime. -/
def checkPrime (K q : Nat) (orbits : List (List Nat)) (pk : Nat) (cert : Cert) : Bool :=
  let h := (q - 1) / 2
  let M := 2 ^ (h + 2)
  pk == packList M ((List.range (h + 1)).map (badMask K q)) &&
    dfs (leafChk K q orbits) pk M ((1 <<< (h + 1)) - 2) (K - 1) [1] (look pk M 1) 2 cert


end LonelyRunner.Sieve567
