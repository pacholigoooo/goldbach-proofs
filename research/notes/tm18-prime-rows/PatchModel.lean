import ControllersLite

/-!
# An exact two-stack checker with arbitrary hidden tape tails

The intended use is to verify finite obstructions to a completion of the
`Restoring` table of PR 10349. A row numbered 73 below is an unknown command.
The checker must never execute it, including on the last read of a halting test.
-/
namespace PortCheck
open GoldbachPartial
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

abbrev S := Fin 18
abbrev Program := S → Bool → ℕ
def bit (n : ℕ) := decide (n % 2 = 1)
def push (b : Bool) (n : ℕ) := n * 2 + b.toNat
def digit : ℕ → ℕ → Bool
  | a, 0 => bit a
  | a, n+1 => digit (a/2) n
def unpack (s : S) (l r : ℕ) : Config 18 := (s, fun i =>
    match i with
    | .ofNat n => digit r n
    | .negSucc n => digit l n)
def atSlot (m : Machine 18) (s : S) (b : Bool) := if b then (m s).2 else (m s).1
def codeMove (a : ℕ) : Move 18 := (bit a, bit (a/2), ⟨a/4%18, Nat.mod_lt _ (by decide)⟩)
def decode (a : ℕ) : Option (Move 18) := if a < 72 then some (codeMove a) else none
def Realizes (m : Machine 18) (P : Program) :=
    ∀ s b, P s b ≠ 73 → atSlot m s b = decode (P s b)

lemma bit_push (b : Bool) (n : ℕ) : bit (push b n) = b := by
  cases b <;> simp [bit,push]
lemma tail_push (b : Bool) (n : ℕ) : push b n / 2 = n := by
  cases b <;> simp [push]; omega

/-- Width zero fixes the entire stack. Width one hides all its bits.
Other widths used here are powers of two. -/
structure Box where
  s : S
  l : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq, Repr

def point (s : S) (l r : ℕ) : Box := ⟨s,l,r,0,0⟩
def Box.cfg (b : Box) (i j : ℕ) := unpack b.s (b.l+b.u*i) (b.r+b.v*j)
def Box.Has (b : Box) (c : Config 18) := ∃ i j, c = b.cfg i j
lemma has_point {s : S} {l r : ℕ} {c : Config 18} :
    (point s l r).Has c ↔ c = unpack s l r := by
  simp [Box.Has,Box.cfg,point]

def advance (b : Box) (v : Move 18) : Box :=
    if v.2.1 then ⟨v.2.2,push v.1 b.l,b.r/2,b.u*2,b.v/2⟩
    else ⟨v.2.2,b.l/2,push (bit b.l) (push v.1 (b.r/2)),b.u/2,b.v*2⟩
def safe (b : Box) (v : Move 18) : Bool :=
    decide (b.v % 2 = 0) && (v.2.1 || decide (b.u % 2 = 0))
def next (P : Program) (b : Box) : Option Box :=
    let a := P b.s (bit b.r)
    if a < 72 ∧ safe b (codeMove a) then some (advance b (codeMove a)) else none

private lemma tape_move (s : S) (l r : ℕ) (v : Move 18) {m : Machine 18}
    (h : atSlot m s (bit r) = some v) :
    step m (unpack s l r) =
      some (if v.2.1 then unpack v.2.2 (push v.1 l) (r/2)
            else unpack v.2.2 (l/2) (push (bit l) (push v.1 (r/2)))) := by
  unfold atSlot at h
  rw [step]
  change Option.map _ (if bit r then (m s).2 else (m s).1) = _
  rw [h,Option.map_some]
  refine congrArg some ?_
  rcases v with ⟨w,d,q⟩
  cases d <;> apply Prod.ext <;> try rfl
  · funext i
    change (if i + (-1 : ℤ) = 0 then w else (unpack s l r).2 (i + (-1))) =
      (unpack q (l/2) (push (bit l) (push w (r/2)))).2 i
    rcases i with n | n
    · rcases n with _|(_|n)
      · change bit l = bit (push (bit l) (push w (r/2)))
        rw [bit_push]
      · change w = bit (push (bit l) (push w (r/2)) / 2)
        rw [tail_push,bit_push]
      · have eq : (Int.ofNat (n+1+1) + -1) = Int.ofNat (n+1) := by
          change ↑(n+1+1) + (-1 : ℤ) = ↑(n+1)
          omega
        rw [eq,ite_eq_right (by change (↑(n+1) : ℤ) ≠ 0;omega)]
        change digit r (n+1) = digit (push (bit l) (push w (r/2)) / 2 / 2) n
        rw [tail_push,tail_push,digit]
    · have eq : (Int.negSucc n + -1) = Int.negSucc (n+1) := by omega
      rw [eq,ite_eq_right (by omega)]
      rfl
  · funext i
    change (if i + (1 : ℤ) = 0 then w else (unpack s l r).2 (i + 1)) =
      (unpack q (push w l) (r/2)).2 i
    rcases i with n | n
    · have e : Int.ofNat n+1 = Int.ofNat (n+1) := by rfl
      rw [e,ite_eq_right (by change (↑(n+1) : ℤ) ≠ 0;omega)]
      rfl
    · cases n with
      | zero => change w = bit (push w l);rw [bit_push]
      | succ n =>
        rw [show Int.negSucc (n+1)+1 = Int.negSucc n by omega, ite_eq_right (by omega)]
        change digit l n = digit (push w l / 2) n
        rw [tail_push]

private lemma half_add (r v k : ℕ) (ev : v%2 = 0) :
    (r+v*k)/2 = r/2 + v/2*k := by
  have h : v*k = v/2*k*2 := by
    rw [Nat.mul_right_comm (v/2) k 2,show v/2*2=v by omega]
  omega
private lemma bit_add (r v k : ℕ) (ev : v%2 = 0) :
    bit (r+v*k) = bit r := by
  have := half_add r v k ev
  have h : v*k = v/2*k*2 := by
    rw [Nat.mul_right_comm (v/2) k 2,show v/2*2=v by omega]
  unfold bit
  rw [decide_eq_decide]
  omega

lemma next_sound {m : Machine 18} {P : Program} (hm : Realizes m P)
    {b c : Box} (h : next P b = some c) (i j : ℕ) :
    step m (b.cfg i j) = some (c.cfg i j) := by
  unfold next at h
  dsimp only at h
  split at h
  · rename_i good
    have hv := good.1
    have hs := good.2
    have he := hm b.s (bit b.r) (by omega)
    rw [decode,ite_eq_left hv] at he
    have heq := Option.some.inj h
    subst c
    generalize codeMove (P b.s (bit b.r)) = v at he hs ⊢
    have hsafe : b.v % 2 = 0 ∧ (v.2.1 = true ∨ b.u%2=0) := by
      simpa [safe] using hs
    rw [← bit_add b.r b.v j hsafe.1] at he
    unfold Box.cfg
    rw [tape_move _ _ _ _ he]
    rcases v with ⟨w,d,s⟩
    cases d
    · have ev : b.u%2=0 := hsafe.2.resolve_left Bool.false_ne_true
      simp only [advance,Bool.false_eq_true,ite_false,half_add b.r b.v j hsafe.1,
        half_add b.l b.u i ev,bit_add b.l b.u i ev,push]
      rw [Nat.mul_right_comm b.v 2 j]
      have e : b.v*j = b.v/2*j*2 := by
        rw [Nat.mul_right_comm (b.v/2) j 2, show b.v/2*2=b.v by have := hsafe.1;omega]
      congr 2; omega
    · simp only [advance,ite_true,half_add b.r b.v j hsafe.1,push]
      rw [Nat.mul_right_comm b.u 2 i]
      congr 2; omega
  · contradiction

def walk (P : Program) : ℕ → Box → Option Box
  | 0,b => some b
  | n+1,b => (next P b).bind (walk P n)
lemma walk_sound {m : Machine 18} {P : Program} (hm : Realizes m P)
    {b c : Box} {n : ℕ} (h : walk P n b = some c) (i j : ℕ) :
    run m (b.cfg i j) n = some (c.cfg i j) := by
  induction n generalizing b with
  | zero =>
    have := Option.some.inj h
    subst c
    rfl
  | succ n ih =>
    rw [walk] at h
    cases hp : next P b with
    | none => rw [hp] at h;contradiction
    | some d =>
      rw [hp,Option.bind_some] at h
      rw [Nat.add_comm,run_add]
      have h1 : run m (b.cfg i j) 1 = some (d.cfg i j) := next_sound hm hp i j
      rw [h1,Option.bind_some,ih h]

end PortCheck
