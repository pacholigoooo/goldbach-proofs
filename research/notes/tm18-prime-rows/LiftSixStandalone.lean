import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.Prime.Defs

/-!
# LiftSix, an 18-state partial witness

Self-contained extraction from the local team proof (Erdos group).
The basic tape lemmas come from our DualC24 and Cub family.
No trial-division implementation is used.
The entry state is 0, the stop state is 2, and the blank launch state is 13.
The launch state can be relabelled to 0. See the exact failure set below.
-/
namespace LocalDualC24

abbrev State := Fin 18
abbrev Tape := ℤ → Bool
abbrev Cfg := State × Tape
abbrev Move := Bool × Bool × State
abbrev TM := State → Bool → Option Move

def writeMove (t : Tape) (b r : Bool) : Tape := fun i =>
  let j := i + (if r then 1 else -1)
  if j = 0 then b else t j

def step (m : TM) (c : Cfg) : Option Cfg :=
  (m c.1 (c.2 0)).map fun (b,r,q) => (q, writeMove c.2 b r)

def run (m : TM) (c : Cfg) : ℕ → Option Cfg
  | 0 => some c
  | n+1 => (run m c n).bind (step m)

theorem run_add (m : TM) (c : Cfg) (a b : ℕ) :
    run m c (a+b) = (run m c a).bind (fun d => run m d b) := by
  induction b with
  | zero => simp [run]
  | succ b ih =>
    rw [Nat.add_succ, run, ih]
    cases run m c a <;> rfl

def pair (p q : ℕ) : Tape := fun i =>
  decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2))
def output (n : ℕ) : Tape := fun i =>
  decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ)))

abbrev Side := ℕ → Bool
def push (a : Bool) (V : Side) : Side
  | 0 => a
  | n+1 => V n

abbrev z := push false
abbrev o := push true

def block (a : Bool) : ℕ → Side → Side
  | 0,V => V
  | n+1,V => push a (block a n V)

abbrev ones := block true
abbrev zeros := block false

theorem put_last (a : Bool) (n : ℕ) (V : Side) :
    block a n (push a V) = block a (n+1) V := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change push a (block a n (push a V)) = push a (block a (n+1) V)
    rw [ih]

theorem blocks (a : Bool) (n m : ℕ) (V : Side) :
    block a n (block a m V) = block a (n+m) V := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [block,ih]

theorem o_last (n : ℕ) (V : Side) : ones n (o V) = ones (n+1) V := put_last true n V
theorem z_last (n : ℕ) (V : Side) : zeros n (z V) = zeros (n+1) V := put_last false n V

theorem zip_zero_runs (a b : ℕ) (V : Side) :
    zeros a (z (zeros b V)) = z (zeros (a+b) V) := by
  rw [z_last]
  change block false (a+1) (block false b V) = block false ((a+b)+1) V
  rw [blocks, Nat.succ_add]

def zip (L R : Side) : Tape
  | .ofNat 0 => R 0
  | .ofNat (i+1) => L i
  | .negSucc i => R (i+1)

def rev (L R : Side) : Tape
  | .ofNat i => L i
  | .negSucc i => R i

theorem flip_zip (a : Bool) (L R : Side) :
    zip L (push a R) = rev (push a L) R := by
  funext i
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem forward_tape (a b : Bool) (L R : Side) :
    writeMove (zip L (push a R)) b false = zip (push b L) R := by
  funext i
  cases i with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have h : Int.ofNat (n+2) + (-1) = Int.ofNat (n+1) := by
          change ((n+2 : ℕ) : ℤ) + (-1) = ((n+1 : ℕ) : ℤ)
          omega
        have hn : Int.ofNat (n+1) ≠ 0 := by change ((n+1 : ℕ) : ℤ) ≠ 0; omega
        simp only [writeMove,Bool.false_eq_true,ite_false,h,hn]
        rfl
  | negSucc n =>
    have h : Int.negSucc n + (-1) = Int.negSucc (n+1) := by omega
    have hn : Int.negSucc (n+1) ≠ 0 := by omega
    simp only [writeMove,Bool.false_eq_true,ite_false,h,hn]
    rfl

theorem backward_tape (a b : Bool) (L R : Side) :
    writeMove (rev (push a L) R) b true = rev L (push b R) := by
  funext i
  cases i with
  | ofNat n =>
    have h : Int.ofNat n + 1 = Int.ofNat (n+1) := by
      change (n : ℤ) + 1 = ((n+1 : ℕ) : ℤ)
      omega
    have hn : Int.ofNat (n+1) ≠ 0 := by change ((n+1 : ℕ) : ℤ) ≠ 0; omega
    simp only [writeMove,ite_true,h,hn,ite_false]
    rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      have h : Int.negSucc (n+1) + 1 = Int.negSucc n := by omega
      have hn : Int.negSucc n ≠ 0 := by omega
      simp only [writeMove,ite_true,h,hn,ite_false]
      rfl

def start (p : ℕ) (L R : Side) : Cfg :=
  (14, rev (ones (p+1) (z L)) (z R))

def seg (n : ℕ) (V : Side) : Side := ones n (z V)

theorem seg_at (n i : ℕ) (V : Side) :
    seg n V i = if i < n then true else if i = n then false else V (i-(n+1)) := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => simp [seg,ones,z,block,push]
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change seg n V i = _
      rw [ih]
      simp only [Nat.succ_lt_succ_iff,Nat.succ.injEq,Nat.succ_sub_succ_eq_sub]

structure Band (t : Tape) (p : ℕ) : Prop where
  left : t (-1) = false
  body : ∀ i : ℤ, 0 ≤ i → i ≤ (p : ℤ) → t i = true
  right : t ((p : ℤ)+1) = false

def beyond (p : ℕ) (t : Tape) : Side := fun n => t ((p : ℤ)+2+n)
def behind (t : Tape) : Side := fun n => t (-2-(n : ℤ))

theorem enter_eq {p : ℕ} {t : Tape} (ht : Band t p) :
    start p (beyond p t) (behind t) = (14,t) := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | ofNat n =>
    change seg (p+1) (beyond p t) n = t (n : ℤ)
    rw [seg_at]
    split
    · exact (ht.body _ (by omega) (by omega)).symm
    · split
      · rw [show (n : ℤ) = (p : ℤ)+1 by omega,ht.right]
      · unfold beyond
        congr 1
        omega
  | negSucc n =>
    cases n with
    | zero => exact ht.left.symm
    | succ n =>
      change t (-2-(n : ℤ)) = t (Int.negSucc (n+1))
      congr 1
      omega

theorem pair_band (p q : ℕ) : Band (pair p q) p := by
  constructor
  · simp [pair]
    omega
  · intro i hi hi'
    simp [pair,hi,hi']
  · simp [pair]
    omega

end LocalDualC24

namespace LocalDualC24.ReturnGate.Fold
set_option maxHeartbeats 800000

variable {m : TM} {c d e : Cfg}

def Goes (m : TM) (c d : Cfg) : Prop := ∃ n, run m c n = some d

theorem Goes.trans (g : Goes m c d) (h : Goes m d e) : Goes m c e := by
  obtain ⟨i,hi⟩ := g
  obtain ⟨j,hj⟩ := h
  exact ⟨i+j,by rw [run_add,hi];exact hj⟩

theorem left (s : State) (a b : Bool) (v : State)
    (h : m s a = some (b,false,v)) (L R : Side) :
    Goes m (s,rev (push a L) R) (v,zip (push b L) R) := by
  rw [← flip_zip]
  refine ⟨1,?_⟩
  have ht : zip L (push a R) 0 = a := rfl
  simp only [run, step, Option.bind_some,ht,h,Option.map_some,forward_tape]

theorem right (s : State) (a b : Bool) (v : State)
    (h : m s a = some (b,true,v)) (L R : Side) :
    Goes m (s,rev (push a L) R) (v,rev L (push b R)) := by
  refine ⟨1,?_⟩
  have ht : rev (push a L) R 0 = a := rfl
  simp only [run, step, Option.bind_some,ht,h,Option.map_some,backward_tape]

def nil : Side := fun _ => false

theorem z_nil : z nil = nil := by
  funext n
  cases n <;> rfl

theorem input_eq (p q : ℕ) :
    (14,pair p q) = start p (ones (q+1) (z nil)) nil := by
  have t := enter_eq (pair_band p q)
  have a : beyond p (pair p q) = ones (q+1) (z nil) := by
    funext i
    change beyond p (pair p q) i = seg (q+1) nil i
    rw [seg_at]
    simp only [beyond,pair,nil]
    split_ifs <;> simp <;> omega
  have b : behind (pair p q) = nil := by
    funext i
    simp only [behind,pair,nil]
    simp;omega
  rw [a,b] at t
  exact t.symm

theorem west (s : State) (a b : Bool) (v : State)
    (h : m s a = some (b,false,v)) (L R : Side) :
    Goes m (s,zip L (push a R)) (v,zip (push b L) R) := by
  rw [flip_zip]
  exact left s a b v h L R

theorem east (s : State) (a b : Bool) (v : State)
    (h : m s a = some (b,true,v)) (L R : Side) :
    Goes m (s,zip L (push a R)) (v,rev L (push b R)) := by
  rw [flip_zip]
  exact right s a b v h L R

theorem across (s : State) (h : m s true = some (true,false,s)) (n : ℕ) (L R : Side) :
    Goes m (s,zip L (ones n R)) (s,zip (ones n L) R) := by
  induction n generalizing L with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    have g := ih (o L)
    rw [o_last] at g
    exact (west s true true s h L (ones n R)).trans g

namespace Six
abbrev FiniteTape := List ℤ
abbrev FCfg := State × ℤ × FiniteTape

def decode (c : FCfg) : Cfg :=
  (c.1,fun i => decide (c.2.1 + i ∈ c.2.2))

def changeCell (L : FiniteTape) (x : ℤ) (b : Bool) : FiniteTape :=
  if b then x :: L else L.filter (fun y => decide (y ≠ x))

theorem change_mem (L : FiniteTape) (x y : ℤ) (b : Bool) :
    decide (y ∈ changeCell L x b) = if y = x then b else decide (y ∈ L) := by
  by_cases he : y=x
  · subst y; cases b <;> simp [changeCell]
  · cases b <;> simp [changeCell,he]

def fs (m : TM) (c : FCfg) : Option FCfg :=
  (m c.1 (decide (c.2.1 ∈ c.2.2))).map fun (b,r,s) =>
    (s,c.2.1+(if r then 1 else -1),changeCell c.2.2 c.2.1 b)

theorem fs_spec (m : TM) (c : FCfg) :
    (fs m c).map decode = step m (decode c) := by
  rcases c with ⟨s,x,L⟩
  simp only [fs,step,decode,Int.add_zero]
  cases m s (decide (x ∈ L)) with
  | none => rfl
  | some v =>
    obtain ⟨b,r,q⟩ := v
    simp only [Option.map_some]
    apply congrArg some
    apply Prod.ext
    · rfl
    · funext i
      let d : ℤ := if r then 1 else -1
      change decide (x+d+i ∈ changeCell L x b) =
        (if i+d=0 then b else decide (x+(i+d) ∈ L))
      rw [change_mem, show x+d+i=x+(i+d) by omega]
      split_ifs <;> first | rfl | omega

def frun (m : TM) (c : FCfg) : ℕ → Option FCfg
  | 0 => some c
  | n+1 => (frun m c n).bind (fs m)

theorem frun_spec (m : TM) (c : FCfg) (n : ℕ) :
    (frun m c n).map decode = run m (decode c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frun,run,← ih]
    cases frun m c n with
    | none => rfl
    | some d => exact fs_spec m d

end Six
end LocalDualC24.ReturnGate.Fold

/- A single exceptional branch with the first even composite fixed. Does not prove the original theorem. -/
namespace LocalDualC24.ReturnGate.Fold.Lift
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

def m : TM := fun s a =>
  match s.val with
  | 0 => if a then some (false,true,1) else some (false,false,16)
  | 1 => if a then some (true,true,2) else some (true,true,11)
  | 2 => if a then some (true,true,3) else none
  | 3 => if a then some (true,true,4) else some (false,true,1)
  | 4 => if a then some (true,true,8) else some (false,true,11)
  | 5 => if a then some (false,false,6) else some (false,false,9)
  | 6 => if a then some (true,false,6) else some (true,false,7)
  | 7 => if a then some (true,false,6) else some (false,true,0)
  | 8 => if a then some (true,true,9) else some (true,true,14)
  | 9 => if a then some (true,true,10) else some (false,true,15)
  | 10 => if a then some (true,true,10) else some (true,true,14)
  | 11 => if a then some (true,true,12) else some (true,false,12)
  | 12 => if a then some (true,true,13) else some (true,false,15)
  | 13 => if a then some (true,true,17) else some (true,true,3)
  | 14 => if a then some (true,false,15) else some (true,false,14)
  | 15 => if a then some (true,false,5) else some (false,false,0)
  | 16 => if a then some (true,false,16) else some (true,true,14)
  | _ => if a then some (true,true,16) else some (true,true,14)

def wheel (k : ℕ) : State := if k=0 then 8 else if k=1 then 9 else 10
theorem wheel_step (k : ℕ) : m (wheel k) true = some (true,true,wheel (k+1)) := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rfl

theorem wheel_stop (k : ℕ) :
    (k=1 ∧ m (wheel k) false = some (false,true,15)) ∨
    (k≠1 ∧ m (wheel k) false = some (true,true,14)) := by
  match k with
  | 0 => exact .inr ⟨by decide,rfl⟩
  | 1 => exact .inl ⟨rfl,rfl⟩
  | n+2 => exact .inr ⟨by omega,rfl⟩

theorem sweep (k n : ℕ) (L R : Side) :
    Goes m (wheel k,rev (ones n L) R) (wheel (k+n),rev L (ones n R)) := by
  induction n generalizing k R with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    have b := ih (k+1) (o R)
    rw [o_last,show k+1+n=k+(n+1) by omega] at b
    exact (right _ true true _ (wheel_step k) (ones n L) R).trans b

theorem home (k : ℕ) (L : Side) :
    Goes m (6,zip L (ones k (z (z nil)))) (0,rev (ones (k+1) L) (z nil)) := by
  have j := across 6 (m:=m) rfl k L (z (z nil))
  have k1 := west 6 false true 7 (m:=m) rfl (ones k L) (z nil)
  exact j.trans (k1.trans (east 7 false false 0 rfl (ones (k+1) L) nil))

theorem nonzero_end (s : State) (hs : m s false = some (true,true,14)) (p q : ℕ) :
    Goes m (s,rev (z (o (ones q (z nil)))) (ones (p+1) (z (z nil))))
      (0,pair p (q+1)) := by
  let Y := ones q (z nil)
  let U := ones p (z (z nil))
  have a := right s false true 14 hs (o Y) (o U)
  have b := left 14 true true 15 (m:=m) rfl Y (o (o U))
  have c := west 15 true true 5 (m:=m) rfl (o Y) (o U)
  have d := west 5 true false 6 (m:=m) rfl (o (o Y)) U
  have e := home p (z (o (o Y)))
  have conn := a.trans (b.trans (c.trans (d.trans e)))
  have pair0 := congrArg Prod.snd (input_eq p (q+1))
  change pair p (q+1) = _ at pair0
  rw [pair0]
  exact conn

theorem pass (k q : ℕ) :
    Goes m (wheel k,rev (z (o (ones q (z nil)))) (ones (k+4) (z (z nil))))
      (0,pair (k+3) (q+1)) := by
  rcases wheel_stop k with ⟨_,h⟩|⟨_,h⟩
  · let Y := ones q (z nil)
    let U := ones (k+3) (z (z nil))
    have a := right _ false false _ h (o Y) (o U)
    have b := left 15 true true 5 (m:=m) rfl Y (z (o U))
    have c := west 5 false false 9 (m:=m) rfl (o Y) (o U)
    have d := east 9 true true 10 (m:=m) rfl (z (o Y)) U
    exact a.trans (b.trans (c.trans (d.trans (nonzero_end 10 rfl (k+3) q))))
  · exact nonzero_end _ h (k+3) q

def beginCfg (p q : ℕ) : Cfg :=
  (0,rev (ones (p+1) (z (ones (q+1) (z nil)))) (z nil))

theorem asPair (p q : ℕ) : (0,pair p q) = beginCfg p q :=
  by
    have h := congrArg Prod.snd (input_eq p q)
    apply Prod.ext
    · rfl
    · exact h

theorem lead (L R : Side) :
    Goes m (1,rev (o (o (o L))) R) (4,rev L (o (o (o R)))) := by
  have a := right 1 true true 2 (m:=m) rfl (o (o L)) R
  have b := right 2 true true 3 (m:=m) rfl (o L) (o R)
  exact a.trans (b.trans (right 3 true true 4 rfl L (o (o R))))


theorem ext (k : ℕ) (L R : Side) :
    Goes m (4,rev (ones (k+1) L) R) (wheel k,rev L (ones (k+1) R)) := by
  have u := sweep 0 k L (o R)
  rw [Nat.zero_add,o_last] at u
  exact (right 4 true true 8 (m:=m) rfl (ones k L) R).trans u

theorem down (k q : ℕ) :
    Goes m (0,pair (k+4) q) (0,pair (k+3) (q+1)) := by
  let L := z (ones (q+1) (z nil))
  let T := z (z nil)
  have a := right 0 true false 1 (m:=m) rfl (ones (k+4) L) (z nil)
  have b := lead (ones (k+1) L) T
  have c := ext k L (ones 3 T)
  change Goes m (4,rev (ones (k+1) L) (ones 3 T)) (wheel k,rev L (block true (k+1) (block true 3 T))) at c
  rw [blocks] at c
  rw [asPair]
  exact a.trans (b.trans (c.trans (pass k q)))

def T (p : ℕ) := ones p (z (z nil))
def U (p q : ℕ) := ones (q+1) (z (T p))

theorem arrive2 (k : ℕ) :
    Goes m (0,pair 2 (k+2)) (4,rev (ones k (z (z nil))) (U 2 2)) := by
  let L := z (z nil)
  have a := right 0 true false 1 (m:=m) rfl (o (o (z (ones (k+3) L)))) (z nil)
  have b := right 1 true true 2 (m:=m) rfl (o (z (ones (k+3) L))) L
  have c := right 2 true true 3 (m:=m) rfl (z (ones (k+3) L)) (o L)
  have d := right 3 false false 1 (m:=m) rfl (ones (k+3) L) (o (o L))
  have e := lead (ones k L) (z (T 2))
  rw [asPair]
  simpa only [beginCfg,U,L,T,z_nil] using! a.trans (b.trans (c.trans (d.trans e)))

theorem ready2 (k : ℕ) :
    Goes m (0,pair 2 (k+3)) (wheel k,rev (z (z nil)) (U 2 (k+3))) := by
  have e := ext k (z (z nil)) (U 2 2)
  unfold U ones at e
  rw [blocks] at e
  exact (arrive2 (k+1)).trans e

theorem merge_tail (p q : ℕ) (hp : 1≤p) (hq : 2≤q) :
    Goes m (15,zip (o (o nil)) (U p q)) (0,pair (p+q) 2) := by
  let Z := z (ones 3 nil)
  have d := west 15 true true 5 (m:=m) rfl (o (o nil)) (ones q (z (T p)))
  have e := west 5 true false 6 (m:=m) rfl (ones 3 nil) (ones (q-1) (z (T p)))
  have hq0 : ones q (z (T p)) = push true (ones (q-1) (z (T p))) := by
    have u : ones (q-1+1) (z (T p)) = push true (ones (q-1) (z (T p))) := rfl
    rwa [show q-1+1=q by omega] at u
  change Goes m (15,zip (o (o nil)) (U p q)) (5,zip (ones 3 nil) (ones q (z (T p)))) at d
  rw [hq0] at d
  have f := across 6 (m:=m) rfl (q-1) Z (z (T p))
  have g := west 6 false true 7 (m:=m) rfl (ones (q-1) Z) (T p)
  have i := west 7 true true 6 (m:=m) rfl (o (ones (q-1) Z)) (T (p-1))
  change Goes m (7,zip _ (T (p-1+1))) _ at i
  rw [show p-1+1=p by omega] at i
  have j := home (p-1) (o (o (ones (q-1) Z)))
  have u := d.trans (e.trans (f.trans (g.trans (i.trans j))))
  change Goes m _ (0,rev (block true (p-1+1) (block true (q-1+2) Z)) (z nil)) at u
  rw [blocks,show p-1+1+(q-1+2)=p+q+1 by omega] at u
  rw [asPair]
  simpa only [beginCfg,Z,z_nil] using! u

theorem merge {s : State} (h : m s false = some (true,true,14)) (p q : ℕ)
    (hp : 1≤p) (hq : 2≤q) :
    Goes m (s,rev (z (z nil)) (U p q)) (0,pair (p+q) 2) := by
  have a := right _ false true 14 h (z nil) (U p q)
  have b := left 14 false true 14 (m:=m) rfl nil (o (U p q))
  have c := west 14 true true 15 (m:=m) rfl (o nil) (U p q)
  exact a.trans (b.trans (c.trans (merge_tail p q hp hq)))

theorem two (q : ℕ) (hq : 2≤q) (ne : q≠4) :
    Goes m (0,pair 2 q) (0,pair (2+q) 2) := by
  by_cases h : q=2
  · subst q
    have a := right 4 false false 11 (m:=m) rfl (z nil) (U 2 2)
    have b := left 11 false true 12 (m:=m) rfl nil (z (U 2 2))
    have c := west 12 false true 15 (m:=m) rfl (o nil) (U 2 2)
    exact (arrive2 0).trans (a.trans (b.trans (c.trans (merge_tail 2 2 (by decide) (by decide)))))
  · have a := ready2 (q-3)
    rw [show q-3+3=q by omega] at a
    have b := (wheel_stop (q-3)).resolve_left fun e => by have := e.1; omega
    exact a.trans (merge b.2 _ _ (by decide) hq)

theorem two_four : Goes m (0,pair 2 4) (0,pair 1 5) := by
  have a := right 9 false false 15 (m:=m) rfl (z nil) (U 2 4)
  have b := left 15 false false 0 (m:=m) rfl nil (z (U 2 4))
  have c := west 0 false false 16 (m:=m) rfl (z nil) (U 2 4)
  have d := across 16 (m:=m) rfl 5 (z (z nil)) (z (T 2))
  have e := nonzero_end 16 rfl 1 4
  have f := (ready2 1).trans (a.trans (b.trans (c.trans d)))
  have j : Goes m (16,zip (ones 5 (z (z nil))) (z (T 2))) (0,pair 1 5) := by
    rw [flip_zip]
    simpa only [T,z_nil] using! e
  exact f.trans j

theorem arrive3 (k : ℕ) :
    Goes m (0,pair 3 (k+2)) (17,rev (ones k (z (z nil))) (U 3 2)) := by
  let L := z (z nil)
  let Y := z (ones (k+3) L)
  have a := right 0 true false 1 (m:=m) rfl (ones 3 Y) (z nil)
  have b := lead Y L
  have c := right 4 false false 11 (m:=m) rfl (ones (k+3) L) (T 3)
  have d := right 11 true true 12 (m:=m) rfl (ones (k+2) L) (z (T 3))
  have e := right 12 true true 13 (m:=m) rfl (ones (k+1) L) (o (z (T 3)))
  have f := right 13 true true 17 (m:=m) rfl (ones k L) (o (o (z (T 3))))
  rw [asPair]
  simpa only [beginCfg,U,T,Y,L,z_nil] using! a.trans (b.trans (c.trans (d.trans (e.trans f))))

theorem ready3 (k : ℕ) :
    Goes m (0,pair 3 (k+3)) (16,rev (ones k (z (z nil))) (U 3 3)) :=
  (arrive3 (k+1)).trans (right 17 true true 16 (m:=m) rfl (ones k (z (z nil))) (U 3 2))

theorem low3 (q : ℕ) (hq : 2≤q) (e : q≤3) :
    Goes m (0,pair 3 q) (0,pair (3+q) 2) := by
  rcases (show q=2 ∨ q=3 by omega) with rfl|rfl
  · exact (arrive3 0).trans (merge (s:=17) rfl 3 2 (by decide) (by decide))
  · exact (ready3 0).trans (merge (s:=16) rfl 3 3 (by decide) (by decide))

theorem high3 (k : ℕ) :
    Goes m (0,pair 3 (k+4)) (0,pair 2 (k+5)) := by
  let L := z (z nil)
  have a := left 16 true true 16 (m:=m) rfl (ones k L) (U 3 3)
  have b := across 16 (m:=m) rfl 4 (ones (k+1) L) (z (T 3))
  have f := (ready3 (k+1)).trans (a.trans b)
  have e := nonzero_end 16 rfl 2 (k+4)
  change Goes m _ (16,zip (block true 4 (block true (k+1) L)) (z (T 3))) at f
  rw [blocks,show 4+(k+1)=k+5 by omega] at f
  have h : Goes m (16,zip (ones (k+5) L) (z (T 3))) (0,pair 2 (k+5)) := by
    rw [flip_zip]
    simpa only [L,T,z_nil] using! e
  exact f.trans h

theorem reduce (k q : ℕ) :
    Goes m (0,pair (k+3) q) (0,pair 3 (q+k)) := by
  induction k generalizing q with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    rw [show q+(k+1)=(q+1)+k by omega]
    exact (down k q).trans (ih (q+1))

theorem from3 (q : ℕ) (hq : 2≤q) :
    Goes m (0,pair 3 q) (0,pair (3+q) 2) := by
  by_cases h : q≤3
  · exact low3 q hq h
  · have a := high3 (q-4)
    rw [show q-4+4=q by omega,show q-4+5=q+1 by omega] at a
    have b := a.trans (two (q+1) (by omega) (by omega))
    rwa [show 2+(q+1)=3+q by omega] at b

theorem strict {p q a b : ℕ} (u : Goes m (0,pair p q) (0,pair a b)) (h : p ≠ a) :
    ∃ n : ℕ, 0<n ∧ run m (0,pair p q) n = some (0,pair a b) := by
  obtain ⟨n,hu⟩ := u
  cases n with
  | zero =>
    have e : pair p q = pair a b := congrArg Prod.snd (Option.some.inj hu)
    rcases lt_or_gt_of_ne h with h|h
    · have w:=congrFun e ((p:ℤ)+1)
      have A : pair p q ((p:ℤ)+1) = false := by simp [pair]; omega
      have B : pair a b ((p:ℤ)+1) = true := by simp [pair]; omega
      rw [A,B] at w
      contradiction
    · have w:=congrFun e ((a:ℤ)+1)
      have A : pair a b ((a:ℤ)+1) = false := by simp [pair]; omega
      have B : pair p q ((a:ℤ)+1) = true := by simp [pair]; omega
      rw [A,B] at w
      contradiction
  | succ n => exact ⟨_,by omega,hu⟩


theorem pp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∃ n : ℕ, 0<n ∧ run m (0,pair p q) n = some (0,pair (p+q) 2) := by
  have sp := hp.two_le
  have sq := hq.two_le
  by_cases u : p=2
  · subst p
    have ne : q≠4 := by
      intro h
      subst q
      exact (by decide : ¬Nat.Prime 4) hq
    exact strict (two q sq ne) (by omega)
  · have a := (reduce (p-3) q).trans (from3 _ (by omega))
    rw [show p-3+3=p by omega,show 3+(q+(p-3))=p+q by omega] at a
    exact strict a (by omega)

theorem np (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (h : 3 ≤ p ∨ q=4)
    (ne : ¬(p.Prime ∧ q.Prime)) :
    ∃ n : ℕ, 0<n ∧ run m (0,pair p q) n = some (0,pair (p-1) (q+1)) := by
  by_cases v : p=2
  · subst p
    have eq := h.resolve_left (by decide)
    subst q
    exact strict two_four (by decide)
  by_cases u : p=3
  · subst p
    have q4 : 4≤q := by
      by_contra e
      rcases (show q=2 ∨ q=3 by omega) with rfl|rfl <;> exact ne (by decide)
    have a := high3 (q-4)
    rw [show q-4+4=q by omega,show q-4+5=q+1 by omega] at a
    exact strict a (by decide)
  · have a := down (p-4) q
    rw [show p-4+4=p by omega,show p-4+3=p-1 by omega] at a
    exact strict a (by omega)

open Six (FCfg decode frun frun_spec)
def init : FCfg := (13,0,[])
def win : FCfg := (0,-1,[-1,0,1,3,4,5,4,3,3,0])
theorem boot : run m (13,fun _ => false) 15 = some (0,pair 2 2) := by
  have u : decode init = (13,fun _ => false) := by simp [init,decode]
  have a : decode win = (0,pair 2 2) := by
    apply Prod.ext
    · rfl
    · funext i
      apply Bool.eq_iff_iff.mpr
      simp [win,decode,pair]
      omega
  have f : frun m init 15 = some win := by decide +kernel
  rw [← u,← frun_spec,f,Option.map_some,a]

theorem unit_run (q : ℕ) :
    run m (0,pair 1 q) 2 = some (2,output (q+1)) := by
  let t := pair 1 q
  let a := writeMove t false true
  have h1 : t 0 = true := by simp [t,pair]
  have h2 : a 0 = true := by simp [a,t,pair,writeMove]
  have h3 : writeMove a true true = output (q+1) := by
    funext i
    simp only [a,t,writeMove,ite_true,pair,output]
    apply Bool.eq_iff_iff.mpr
    split_ifs <;> simp <;> omega
  have o1 : m 0 true = some (false,true,1) := rfl
  have m1 : m 1 true = some (true,true,2) := rfl
  change run m (0,t) 2 = _
  simp only [a] at h2 h3
  simp only [run,step,h1,h2,h3,o1,m1,Option.bind_some,Option.map_some]

theorem no_successor (n : ℕ) : step m (2,output n) = none := by
  have h : output n 0 = false := by simp [output]
  have u : m 2 false = none := rfl
  simp [step,h,u]

theorem combined :
    run m (13,fun _ => false) 15 = some (0,pair 2 2) ∧
    (∀ q, run m (0,pair 1 q) 2 = some (2,output (q+1))) ∧
    (∀ n, step m (2,output n) = none) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → ∃ n : ℕ, 0<n ∧
      run m (0,pair p q) n = some (0,pair (p+q) 2)) ∧
    (∀ p q : ℕ, 2≤p → 2≤q → (3≤p ∨ q=4) → ¬(p.Prime ∧ q.Prime) →
      ∃ n : ℕ, 0<n ∧ run m (0,pair p q) n = some (0,pair (p-1) (q+1))) :=
  ⟨boot,unit_run,no_successor,fun _ _ => pp,np⟩

#print axioms combined


theorem jump (q : ℕ) (hq : 5≤q) :
    ∃ n : ℕ, 0<n ∧ run m (0,pair 2 q) n = some (0,pair 2 (q+2)) := by
  obtain ⟨i,hi,h⟩ := strict (two q (by omega) (by omega)) (by omega)
  have a := reduce (q-1) 2
  rw [show q-1+3=2+q by omega, show 2+(q-1)=q+1 by omega] at a
  have b := high3 (q-3)
  rw [show q-3+4=q+1 by omega,show q-3+5=q+2 by omega] at b
  obtain ⟨j,jj⟩ := a.trans b
  exact ⟨i+j,by omega,by rw [run_add,h,Option.bind_some,jj]⟩

theorem perpetual (q n : ℕ) (hq : 5≤q) : run m (0,pair 2 q) n ≠ none := by
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    obtain ⟨i,hi,e⟩ := jump q hq
    by_cases u : i ≤ n
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
      rw [run_add,e,Option.bind_some]
      exact ih j (by omega) _ (by omega)
    · intro h
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
      rw [run_add,h] at e
      contradiction

theorem miss (q : ℕ) (hq : 5≤q) : ¬Goes m (0,pair 2 q) (0,pair 1 (q+1)) := by
  rintro ⟨i,h⟩
  apply perpetual q (i+3) hq
  rw [run_add,h,Option.bind_some,show 3=2+1 by decide,run,unit_run,Option.bind_some,no_successor]

#print axioms miss
end LocalDualC24.ReturnGate.Fold.Lift
