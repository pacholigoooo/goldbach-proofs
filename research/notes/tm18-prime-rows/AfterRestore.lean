import ControllersLite
import PrimeRows

/-!
# The turnaround in Marscarponetomako's PR 10349

This extension uses the definitions and verified reachability theorem of
Controllers.lean at 9ddc78d8aa5c1731544c98ea38adc471d1617391.
It adds a uniform obstruction after the tape has been repaired.
The eight transitions below suffice. No transition out of a blank start is assumed.
-/
namespace AfterRestore
open GoldbachPartial GoldbachPartial.Restoring

variable {M : Machine 18}
structure Tail (M : Machine 18) : Prop where
  Y1 : (M 16).2 = some (true,true,16)
  Y0 : (M 16).1 = some (false,false,17)
  Q1 : (M 17).2 = some (false,true,5)
  E0 : (M 5).1 = some (true,false,9)
  J0 : (M 9).1 = some (true,false,4)
  D1 : (M 4).2 = some (true,false,4)
  D0 : (M 4).1 = some (true,false,15)
  X0 : (M 15).1 = some (false,true,14)

private theorem move {s u : Fin 18} {x y : ℤ} {w z : Bits} {b v d : Bool}
    {c : Config 18} {k : ℕ}
    (p : run M c k = some (atHead s x w))
    (read : w x = b)
    (inst : (if b then (M s).2 else (M s).1) = some (v,d,u))
    (dx : x + (if d then 1 else -1) = y)
    (write : ∀ i, (if i = x then v else w i) = z i) :
    run M c (k+1) = some (atHead u y z) := by
  change (run M c k).bind (step M) = _
  rw [p]
  simp only [Option.bind_some,step,atHead,zero_add,read,inst,Option.map_some]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  dsimp only
  rw [← write]
  have : i + (if d then (1 : ℤ) else -1) + x = i + y := by omega
  rw [this]
  have test : (i + (if d then (1 : ℤ) else -1) = 0) ↔ i+y = x := by omega
  simp only [test]

private theorem keep {s u : Fin 18} {x y : ℤ} {w : Bits} {b d : Bool}
    {c : Config 18} {k : ℕ}
    (p : run M c k = some (atHead s x w))
    (read : w x = b)
    (inst : (if b then (M s).2 else (M s).1) = some (b,d,u))
    (dx : x + (if d then 1 else -1) = y) :
    run M c (k+1) = some (atHead u y w) :=
  move p read inst dx (by
    intro i
    split
    · subst i; exact read.symm
    · rfl)

private theorem scan (g : Tail M) {x : ℤ} {w : Bits} {c : Config 18} {k : ℕ}
    (h : run M c k = some (atHead 4 x w))
    (n : ℕ) (on : ∀ i, x-n < i → i ≤ x → w i = true) :
    run M c (k+n) = some (atHead 4 (x-n) w) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have e := ih (by intro i a b; exact on i (by omega) b)
    exact keep (d:=false) e (on _ (by omega) (by omega)) g.D1
      (by change x - (n:ℤ) + (-1) = _; omega)

def flat (n : ℕ) : Config 18 := (14, fun i => decide (0 ≤ i ∧ i ≤ (n:ℤ)+3))

set_option maxHeartbeats 1000000 in
/-- For p at least three the ready tape loses the location of its break. -/
theorem collapse (g : Tail M) (p q : ℕ) (hp : 3 ≤ p) :
    run M (turnaround p q) (p+8) = some (flat (p+q)) := by
  let w := readyBits p q
  let a : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p:ℤ)+q+2 ∧ i ≠ (p:ℤ) ∧ i ≠ (p:ℤ)-1)
  let b : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p:ℤ)+q+2 ∧ i ≠ (p:ℤ)-1)
  let f : Bits := fun i => decide (0 ≤ i ∧ i ≤ (p:ℤ)+q+2)
  let t : Bits := fun i => decide (-1 ≤ i ∧ i ≤ (p:ℤ)+q+2)
  have h0 : run M (turnaround p q) 0 = some (atHead 16 ((p:ℤ)-3) w) := rfl
  have h1 := keep (b:=true) (d:=true) (u:=16) (y:=(p:ℤ)-2) h0
    (by simp [w,readyBits]; omega) g.Y1 (by simp; omega)
  have h2 := keep (b:=true) (d:=true) (u:=16) (y:=(p:ℤ)-1) h1
    (by simp [w,readyBits]; omega) g.Y1 (by simp; omega)
  have h3 := keep (b:=true) (d:=true) (u:=16) (y:=(p:ℤ)) h2
    (by simp [w,readyBits]; omega) g.Y1 (by simp)
  have h4 := keep (b:=false) (d:=false) (u:=17) (y:=(p:ℤ)-1) h3
    (by simp [w,readyBits]) g.Y0 (by simp; omega)
  have h5 : run M (turnaround p q) 5 = some (atHead 5 p a) := by
    refine move (b:=true) (d:=true) (v:=false) h4 ?_ g.Q1 (by simp) ?_
    · simp [w,readyBits]; omega
    · intro i; apply Bool.eq_iff_iff.mpr
      simp only [w,readyBits,a]; split_ifs <;> simp <;> omega
  have h6 : run M (turnaround p q) 6 = some (atHead 9 ((p:ℤ)-1) b) := by
    refine move (b:=false) (d:=false) (v:=true) h5 ?_ g.E0 (by simp; omega) ?_
    · simp [a]
    · intro i; apply Bool.eq_iff_iff.mpr
      simp only [a,b]; split_ifs <;> simp <;> omega
  have h7 : run M (turnaround p q) 7 = some (atHead 4 ((p:ℤ)-2) f) := by
    refine move (b:=false) (d:=false) (v:=true) h6 ?_ g.J0 (by simp; omega) ?_
    · simp [b]
    · intro i; apply Bool.eq_iff_iff.mpr
      simp only [b,f]; split_ifs <;> simp <;> omega
  have h8 := scan g h7 (p-1) (by intro i l r; simp [f]; omega)
  rw [show (p:ℤ)-2-↑(p-1) = -1 by omega] at h8
  have h9 : run M (turnaround p q) (7+(p-1)+1) = some (atHead 15 (-2) t) := by
    refine move (b:=false) (d:=false) (v:=true) h8 ?_ g.D0 (by decide) ?_
    · simp [f]
    · intro i; apply Bool.eq_iff_iff.mpr
      simp only [f,t]; split_ifs <;> simp <;> omega
  have endrun := keep (b:=false) (d:=true) (u:=14) (y:=-1) h9
    (by simp [t]) g.X0 (by decide)
  rw [show p+8 = 7+(p-1)+1+1 by omega, endrun]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  simp only [atHead,t,flat,decide_eq_decide]
  omega

theorem tailT : Tail T := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem all_pc {p q : ℕ} (hp : p.Prime) (lo : 3 ≤ p) (hq : 2 ≤ q) (np : ¬q.Prime) :
    reaches T (pair 14 p q) (flat (p+q)) :=
  (Tables.tape18 hp hq np).trans ⟨_,by omega,collapse tailT p q lo⟩

theorem incompat (g : Tail M)
    (a : reaches M (pair 14 3 25) (turnaround 3 25))
    (b : reaches M (pair 14 7 21) (turnaround 7 21))
    (start stop : Fin 18) (spec : Spec M start 14 stop) : False := by
  have r : PrimeRows.Rules (step M) (pair 14) (output stop) :=
    ⟨fun p q hp hq => (spec.rules p q hp hq).1,
     fun p q hp hq => (spec.rules p q hp hq).2, spec.boundary, spec.halt⟩
  obtain ⟨u,_,hu⟩ := a.trans ⟨_,by decide,collapse g 3 25 (by decide)⟩
  obtain ⟨v,_,hv⟩ := b.trans ⟨_,by decide,collapse g 7 21 (by decide)⟩
  have m : PrimeRows.Meet (step M) (pair 14 3 25) (pair 14 7 21) :=
    ⟨u,v,flat 28,hu,hv⟩
  have e := (PrimeRows.meet_iff _ _ _ r (PrimeRows.output_injective stop)
    (by decide : 1 ≤ 3) (by decide : 2 ≤ 25) (by decide : 1 ≤ 7) (by decide : 2 ≤ 21)
    (by decide)).mp m
  obtain ⟨i,hi,hi',pi,pj⟩ := e.mpr ⟨5,by decide,by decide,by decide,by decide⟩
  have : i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl
  · exact (by decide : ¬Nat.Prime (3+25-2)) pj
  · exact (by decide : ¬Nat.Prime (3+25-3)) pj

theorem no_spec (start stop : Fin 18) : ¬Spec T start 14 stop :=
  incompat tailT (Tables.tape18 (by decide) (by decide) (by decide))
    (Tables.tape18 (by decide) (by decide) (by decide)) start stop

#print axioms collapse
#print axioms all_pc
#print axioms incompat
#print axioms no_spec
end AfterRestore
