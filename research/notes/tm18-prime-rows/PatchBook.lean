import PatchInputs

/-!
# All 73² completions of the two unobserved commands of Restoring.T

Each entry below is a witness, not a search timeout. The general lemmas
in PatchTests prove the three possible reasons for exclusion. Both finite
books are checked inside Lean. Each row of bookY except 66 works with
Q0 completely unspecified. Case 66 is discharged by bookQ.
-/
namespace PortCheck
open GoldbachPartial
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

inductive Test where
  | encounter (j : Fin 20) (i : ℕ) (f : Fin 20) (l : ℕ)
  | blocked (j : Fin 20) (i : ℕ) (x : ℤ)
  | trapped (j : Fin 20) (i l : ℕ) (d : Side)

def verify (P : Program) : Test → Bool
  | .encounter j i f l => incompatible P (site j).1 i (site j).2 (site f).1 l (site f).2
  | .blocked j i x => badStop P (site j).1 i (site j).2 x
  | .trapped j i l d => drift P (site j).1 i l d

theorem verify_sound {m : Machine 18} {z : S} {P : Program}
    (hh : ∀ k, step m (output z k) = none)
    (f : Forced m z) (r : Realizes m P) (a : Test) (w : verify P a = true) : False := by
  cases a with
  | encounter j i k l =>
    exact incompatible_sound hh r (i:=i) (j:=l) (f j) (f k) w
  | blocked j i x => exact badStop_sound hh r (i:=i) (x:=x) (f j) w
  | trapped j i l d => exact drift_sound hh r (i:=i) (l:=l) (d:=d) (f j) w

def bookY (j : Fin 73) : Test :=
  match j.val with
  | 0 => .encounter 1 62 0 182
  | 1 => .encounter 18 119 7 576
  | 2 => .encounter 9 0 8 50
  | 3 => .encounter 18 121 7 580
  | 4 => .blocked 2 46 1
  | 5 => .encounter 16 0 3 480
  | 6 => .trapped 9 68 173 .east
  | 7 => .encounter 3 112 0 366
  | 8 => .blocked 0 3 1
  | 9 => .blocked 0 3 (-3)
  | 10 => .trapped 2 6 1 .west
  | 11 => .trapped 2 4 39 .west
  | 12 => .blocked 0 1 1
  | 13 => .blocked 0 1 (-3)
  | 14 => .trapped 2 6 1 .west
  | 15 => .trapped 2 4 39 .west
  | 16 => .trapped 2 5 1 .west
  | 17 => .trapped 2 8 43 .west
  | 18 => .blocked 15 81 (-4)
  | 19 => .trapped 2 10 45 .west
  | 20 => .trapped 15 12 82 .west
  | 21 => .trapped 15 16 177 .west
  | 22 => .encounter 3 0 0 112
  | 23 => .trapped 15 18 179 .west
  | 24 => .trapped 2 3 1 .west
  | 25 => .trapped 2 3 1 .west
  | 26 => .trapped 2 6 1 .west
  | 27 => .encounter 3 127 1 208
  | 28 => .trapped 2 1 1 .west
  | 29 => .trapped 2 1 1 .west
  | 30 => .trapped 0 0 32 .exact
  | 31 => .encounter 3 236 1 269
  | 32 => .trapped 0 0 42 .exact
  | 33 => .encounter 9 0 8 48
  | 34 => .encounter 8 0 7 107
  | 35 => .encounter 6 54 3 170
  | 36 => .blocked 2 6 4
  | 37 => .encounter 3 0 0 110
  | 38 => .encounter 4 11 3 9
  | 39 => .trapped 0 0 2 .east
  | 40 => .blocked 0 27 (-4)
  | 41 => .blocked 1 158 (-4)
  | 42 => .trapped 0 0 40 .exact
  | 43 => .encounter 3 256 1 295
  | 44 => .encounter 8 163 4 274
  | 45 => .encounter 19 434 8 1168
  | 46 => .encounter 16 0 3 512
  | 47 => .encounter 19 938 14 62
  | 48 => .blocked 3 2 (-3)
  | 49 => .trapped 2 2 1 .west
  | 50 => .blocked 8 93 1
  | 51 => .blocked 15 91 (-4)
  | 52 => .trapped 2 4 1 .west
  | 53 => .trapped 2 8 1 .west
  | 54 => .trapped 2 7 1 .west
  | 55 => .encounter 1 129 0 261
  | 56 => .trapped 7 3 1 .west
  | 57 => .blocked 2 7 5
  | 58 => .blocked 8 15 1
  | 59 => .blocked 8 57 1
  | 60 => .blocked 2 8 4
  | 61 => .blocked 15 79 (-4)
  | 62 => .blocked 2 20 1
  | 63 => .blocked 2 44 1
  | 64 => .blocked 10 575 1
  | 65 => .encounter 3 0 0 112
  | 66 => .encounter 1 62 0 182
  | 67 => .encounter 18 26 10 727
  | 68 => .encounter 4 9 3 9
  | 69 => .trapped 7 14 96 .west
  | 70 => .trapped 2 12 47 .west
  | 71 => .encounter 3 0 0 116
  | _ => .blocked 0 0 0


def bookQ (j : Fin 73) : Test :=
  match j.val with
  | 0 => .trapped 0 21 11 .west
  | 1 => .encounter 16 0 0 331
  | 2 => .encounter 19 20 3 152
  | 3 => .encounter 11 42 3 122
  | 4 => .blocked 8 11 1
  | 5 => .encounter 3 50 0 124
  | 6 => .blocked 0 163 1
  | 7 => .encounter 16 0 0 400
  | 8 => .trapped 2 8 1 .west
  | 9 => .trapped 2 8 1 .west
  | 10 => .trapped 2 8 1 .west
  | 11 => .blocked 0 8 1
  | 12 => .blocked 0 6 (-1)
  | 13 => .blocked 0 6 (-1)
  | 14 => .blocked 0 6 (-1)
  | 15 => .blocked 0 6 1
  | 16 => .trapped 2 10 1 .west
  | 17 => .blocked 0 10 1
  | 18 => .blocked 3 10 1
  | 19 => .blocked 7 42 (-4)
  | 20 => .trapped 3 8 108 .west
  | 21 => .blocked 15 87 (-4)
  | 22 => .encounter 3 54 0 136
  | 23 => .trapped 2 4 4 .west
  | 24 => .trapped 2 8 1 .west
  | 25 => .trapped 2 8 1 .west
  | 26 => .trapped 2 8 1 .west
  | 27 => .encounter 3 50 0 124
  | 28 => .trapped 2 6 1 .west
  | 29 => .trapped 2 6 1 .west
  | 30 => .trapped 2 6 1 .west
  | 31 => .encounter 3 208 0 59
  | 32 => .blocked 17 52 1
  | 33 => .encounter 16 0 0 404
  | 34 => .trapped 0 0 160 .east
  | 35 => .trapped 3 0 66 .east
  | 36 => .blocked 0 11 1
  | 37 => .blocked 8 23 1
  | 38 => .blocked 0 11 1
  | 39 => .encounter 3 54 0 136
  | 40 => .blocked 8 27 1
  | 41 => .blocked 0 118 (-4)
  | 42 => .blocked 17 50 1
  | 43 => .blocked 2 115 1
  | 44 => .blocked 8 21 1
  | 45 => .trapped 2 4 16 .west
  | 46 => .encounter 9 185 8 175
  | 47 => .encounter 3 200 0 55
  | 48 => .trapped 2 7 1 .west
  | 49 => .trapped 2 7 1 .west
  | 50 => .trapped 2 7 1 .west
  | 51 => .trapped 0 23 13 .west
  | 52 => .trapped 2 9 1 .west
  | 53 => .trapped 2 10 1 .west
  | 54 => .trapped 2 9 1 .west
  | 55 => .encounter 3 48 0 118
  | 56 => .blocked 0 12 1
  | 57 => .blocked 0 12 2
  | 58 => .blocked 0 12 1
  | 59 => .trapped 2 4 4 .west
  | 60 => .blocked 0 13 1
  | 61 => .trapped 2 9 1 .west
  | 62 => .blocked 8 9 1
  | 63 => .blocked 8 9 1
  | 64 => .trapped 2 4 2 .west
  | 65 => .trapped 2 4 2 .west
  | 66 => .trapped 0 4 2 .west
  | 67 => .encounter 19 194 8 0
  | 68 => .trapped 2 5 1 .west
  | 69 => .trapped 2 5 1 .west
  | 70 => .trapped 0 5 1 .east
  | 71 => .trapped 0 5 1 .east
  | _ => .blocked 0 5 (-1)


private theorem checkY : ∀ y : Fin 73, y.val = 66 ∨
    verify (patch y.val 73) (bookY y) = true := by decide +kernel
private theorem checkQ : ∀ q : Fin 73,
    verify (patch 66 q.val) (bookQ q) = true := by decide +kernel

/-- Keeping the Restoring table outside Y1 and Q0 cannot meet even the
pair and terminal rules. The starting state and blank-tape run are unused. -/
theorem no_completion {m : Machine 18} (h : Keeps m) (z : S) (r : Laws m z) : False := by
  have f := forced h r
  obtain ⟨y,hy⟩ := RealCodes (m 16).2
  rcases checkY y with e|v
  · obtain ⟨q,hq⟩ := RealCodes (m 17).1
    rw [e] at hy
    exact verify_sound r.halt f (realize h 66 q.val (fun _ => hy) (fun _ => hq))
      (bookQ q) (checkQ q)
  · exact verify_sound r.halt f (realize h y.val 73 (fun _ => hy) (by simp)) (bookY y) v

theorem no_spec {m : Machine 18} (h : Keeps m) (s z : S) : ¬ Spec m s 14 z := by
  intro e
  exact no_completion h z ⟨e.rules,e.boundary,e.halt⟩

#print axioms no_completion
#print axioms no_spec
end PortCheck
