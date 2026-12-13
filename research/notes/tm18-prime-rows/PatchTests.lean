import PatchModel
import PrimeRows

/-! Three sound certificates for a failed challenge rule. -/
namespace PortCheck
open GoldbachPartial
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
variable {m : Machine 18} {P : Program} {z : S}
  {n t : ℕ} {b c : Box} {x y : Config 18}

def Must (m : Machine 18) (z : S) (x : Config 18) (n : ℕ) :=
    ∃ k, run m x k = some (output z n)

theorem Must.tail (hh : ∀ k, step m (output z k) = none)
    (hx : Must m z x n) (ht : run m x t = some y) : Must m z y n := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k-t,run_tail ht hk (before_halt ht hk (hh n))⟩

theorem Must.walkTo (hh : ∀ k, step m (output z k) = none)
    (hP : Realizes m P) (hx : Must m z (b.cfg 0 0) n)
    (ht : walk P t b = some c) : Must m z (c.cfg 0 0) n :=
  hx.tail hh (walk_sound hP ht 0 0)

def incompatible (P : Program) (a : Box) (i k : ℕ) (b : Box) (j l : ℕ) : Bool :=
    match walk P i a, walk P j b with
    | some c, some d => decide (k ≠ l ∧ c.s = d.s ∧ c.l = d.l ∧ c.r = d.r)
    | _,_ => false

theorem incompatible_sound (hh : ∀ k, step m (output z k) = none)
    (hP : Realizes m P) {a b : Box} {i j k l : ℕ}
    (hx : Must m z (a.cfg 0 0) k) (hy : Must m z (b.cfg 0 0) l)
    (w : incompatible P a i k b j l = true) : False := by
  unfold incompatible at w
  split at w
  · rename_i c d hc hd
    obtain ⟨u,hu⟩ := hx.walkTo hh hP hc
    obtain ⟨v,hv⟩ := hy.walkTo hh hP hd
    obtain ⟨hne,hs,hl,hr⟩ := of_decide_eq_true w
    have e : c.cfg 0 0 = d.cfg 0 0 := by simp [Box.cfg,hs,hl,hr]
    rw [e] at hu
    exact hne (PrimeRows.output_injective z (unique_halt hu hv (hh k) (hh l)).2)
  · contradiction

def badStop (P : Program) (a : Box) (i k : ℕ) (x : ℤ) : Bool :=
    match walk P i a with
    | some b => decide (P b.s (bit b.r) = 72 ∧
        (unpack b.s b.l b.r).2 x ≠ (output (0 : S) k).2 x)
    | _ => false

theorem badStop_sound (hh : ∀ k, step m (output z k) = none)
    (hP : Realizes m P) {a : Box} {i k : ℕ} {x : ℤ}
    (hx : Must m z (a.cfg 0 0) k)
    (w : badStop P a i k x = true) : False := by
  unfold badStop at w
  split at w
  · rename_i b hb
    obtain ⟨u,hu⟩ := hx.walkTo hh hP hb
    obtain ⟨he,hd⟩ := of_decide_eq_true w
    have eh := hP b.s (bit b.r) (by omega)
    rw [he] at eh
    have hh' : step m (b.cfg 0 0) = none := by
      simp only [Box.cfg,Nat.mul_zero,Nat.add_zero]
      change atSlot m b.s (bit b.r) = none at eh
      change Option.map _ (atSlot m b.s (bit b.r)) = none
      rw [eh]
      rfl
    have hz : run m (b.cfg 0 0) 0 = some (b.cfg 0 0) := rfl
    have hy := (unique_halt hz hu hh' (hh k)).2
    simp only [Box.cfg,Nat.mul_zero,Nat.add_zero] at hy
    exact hd (congrFun (congrArg Prod.snd hy) x)
  · contradiction

inductive Side where | east | west | exact
def wall (b : Box) (d : Side) : Box :=
  match d with
  | .east => ⟨b.s,b.l,b.r,1,0⟩
  | .west => ⟨b.s,b.l,b.r,0,2⟩
  | .exact => point b.s b.l b.r

/-- For eastward drift forget the whole left stack. For westward drift
forget the right stack except for the bit under the head. -/
def returns (b c : Box) (d : Side) : Bool :=
    decide (b.s = c.s) && match d with
    | .east => decide (c.v = 0 ∧ b.r = c.r ∧ b.l ≤ c.l)
    | .west => decide (c.u = 0 ∧ b.l = c.l ∧ b.r ≤ c.r ∧ b.r % 2 = c.r % 2 ∧ c.v%2 = 0)
    | .exact => decide (c.u = 0 ∧ c.v = 0 ∧ b.l = c.l ∧ b.r = c.r)

/-- Normalizing the free bits at the start allows either sign of
the change in the unobserved half of the tape. -/
def anchor (b : Box) (d : Side) : Box :=
    match d with
    | .east => point b.s 0 b.r
    | .west => point b.s b.l (b.r%2)
    | .exact => point b.s b.l b.r

theorem anchor_has (b : Box) (d : Side) : (wall (anchor b d) d).Has (b.cfg 0 0) := by
  cases d with
  | east => exact ⟨b.l,0,by simp [Box.cfg,wall,anchor,point]⟩
  | west =>
    refine ⟨0,b.r/2,?_⟩
    simp only [Box.cfg,wall,anchor,point,Nat.mul_zero,Nat.add_zero]
    rw [Nat.mod_add_div]
  | exact => exact ⟨0,0,by simp [Box.cfg,wall,anchor,point]⟩

lemma returns_sound {d : Side} (h : returns b c d = true) (i j : ℕ) :
    (wall b d).Has (c.cfg i j) := by
  obtain ⟨hs,w⟩ := Bool.and_eq_true_iff.mp h
  have e := of_decide_eq_true hs
  cases d with
  | east =>
    obtain ⟨hv,hr,hl⟩ : c.v = 0 ∧ b.r = c.r ∧ b.l ≤ c.l := of_decide_eq_true w
    refine ⟨c.l+c.u*i-b.l,0,?_⟩
    simp only [Box.cfg,wall,e,hv,hr,Nat.zero_mul,Nat.one_mul,Nat.add_zero]
    congr 1;omega
  | west =>
    obtain ⟨hu,hl,hr,hmod,hv⟩ : c.u = 0 ∧ b.l = c.l ∧ b.r ≤ c.r ∧
        b.r%2=c.r%2 ∧ c.v%2=0 := of_decide_eq_true w
    refine ⟨0,(c.r+c.v*j-b.r)/2,?_⟩
    have hmul : c.v*j = c.v/2*j*2 := by
      rw [Nat.mul_right_comm (c.v/2) j 2,show c.v/2*2=c.v by omega]
    simp only [Box.cfg,wall,e,hu,hl,Nat.zero_mul,Nat.add_zero]
    congr 1;omega
  | exact =>
    obtain ⟨hu,hv,hl,hr⟩ : c.u = 0 ∧ c.v = 0 ∧ b.l = c.l ∧ b.r = c.r :=
      of_decide_eq_true w
    exact ⟨0,0,by simp [Box.cfg,wall,e,hu,hv,hl,hr,point]⟩

def drift (P : Program) (a : Box) (i l : ℕ) (d : Side) : Bool :=
    match walk P i a with
    | some b =>
      match walk P l (wall (anchor b d) d) with
      | some c => decide (0<l) && returns (anchor b d) c d
      | _ => false
    | _ => false

lemma no_end (hh : ∀ k, step m (output z k) = none)
    (hP : Realizes m P) {d : Side} {l : ℕ} (hl : 0 < l)
    (hw : walk P l (wall b d) = some c) (hr : returns b c d = true)
    (hx : (wall b d).Has x) (hu : run m x t = some (output z n)) : False := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    obtain ⟨i,j,rfl⟩ := hx
    have h := walk_sound hP hw i j
    have le := before_halt h hu (hh n)
    exact ih (t-l) (by omega) (returns_sound hr i j) (run_tail h hu le)

theorem drift_sound (hh : ∀ k, step m (output z k) = none)
    (hP : Realizes m P) {a : Box} {i k l : ℕ} {d : Side}
    (hx : Must m z (a.cfg 0 0) k)
    (w : drift P a i l d = true) : False := by
  unfold drift at w
  split at w
  · rename_i b hb
    obtain ⟨u,hu⟩ := hx.walkTo hh hP hb
    split at w
    · rename_i c hc
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp w
      exact no_end hh hP (of_decide_eq_true hl) hc hr (anchor_has b d) hu
    · contradiction
  · contradiction

#print axioms incompatible_sound
#print axioms badStop_sound
#print axioms drift_sound
end PortCheck
