import Mathlib.Data.Nat.Prime.Defs

/-! Same-sum encounters in the Goldbach Turing-machine challenge.
The run helpers and output injection are from our LegalTerminal notes.
No assumption about booting, Goldbach, state counts or visit order.
-/
namespace PrimeRows
variable {α : Type} (step : α → Option α)
def run (x : α) (t : ℕ) : Option α :=
  Nat.rec (motive := fun _ => Option α) (some x)
    (fun _ previous => previous.bind step) t
def reaches (x y : α) : Prop := ∃ t : ℕ, 0 < t ∧ run step x t = some y

private theorem offset {x y : α} {s : ℕ}
    (h : run step x s = some y) (j : ℕ) : run step x (s+j) = run step y j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    change (run step x (s+j)).bind step = (run step y j).bind step
    rw [ih]

private theorem past {z : α} (hz : step z = none) (j : ℕ) :
    run step z (j+1) = none := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    change (run step z (j+1)).bind step = none
    rw [ih]
    rfl

private theorem shorten {x y z : α} {t : ℕ}
    (h : reaches step x y) (ht : run step x t = some z) (hz : step z = none) :
    ∃ u < t, run step y u = some z := by
  obtain ⟨s, hs, hxy⟩ := h
  by_cases hl : s ≤ t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hl
    exact ⟨u, by omega, (offset step hxy u).symm.trans ht⟩
  · obtain ⟨j, hj⟩ : ∃ j, s = t+(j+1) := ⟨s-t-1, by omega⟩
    rw [hj,offset step ht,past step hz] at hxy
    contradiction

variable (C : ℕ → ℕ → α) (H : ℕ → α)
structure Rules : Prop where
  both : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → p.Prime ∧ q.Prime →
    reaches step (C p q) (C (p+q) 2)
  miss : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ¬ (p.Prime ∧ q.Prime) →
    reaches step (C p q) (C (p-1) (q+1))
  last : ∀ q : ℕ, 2 ≤ q → reaches step (C 1 q) (H (q+1))
  halt : ∀ n : ℕ, step (H n) = none

theorem output_injective {m : ℕ} (stop : Fin m) :
    Function.Injective (fun n : ℕ => (stop, fun i : ℤ =>
      decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))) := by
  intro a b he
  have ha := congrArg (fun d : Fin m × (ℤ → Bool) => d.2 ((a:ℤ)+1)) he
  have hb := congrArg (fun d : Fin m × (ℤ → Bool) => d.2 ((b:ℤ)+1)) he
  have f {P Q : Prop} [Decidable P] [Decidable Q] (h : decide P = decide Q) : P ↔ Q := by
    constructor
    · intro hp; exact of_decide_eq_true (h.symm.trans (decide_eq_true hp))
    · intro hq; exact of_decide_eq_true (h.trans (decide_eq_true hq))
  have ua := f ha
  have ub := f hb
  omega

/-- Inclusive prime-pair test up to the given first coordinate. -/
def HasPair (p q : ℕ) : Prop :=
  ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i.Prime ∧ (p+q-i).Prime

/-- An encounter at arbitrary times, possibly including either initial configuration. -/
def Meet (x y : α) : Prop :=
  ∃ u v : ℕ, ∃ z, run step x u = some z ∧ run step y v = some z

theorem trans {x y z : α} (f : reaches step x y) (g : reaches step y z) :
    reaches step x z := by
  obtain ⟨s,hs,fs⟩ := f
  obtain ⟨t,_,gt⟩ := g
  exact ⟨s+t, by omega, (offset step fs t).trans gt⟩

theorem meet_of_reaches {x y : α} (f : reaches step x y) : Meet step x y := by
  obtain ⟨s,_,fs⟩ := f
  exact ⟨s,0,y,fs,rfl⟩

private theorem follow {x y w : α} (f : Meet step x y) (g : reaches step x w)
    (hw : step w = none) : ∃ t, run step y t = some w := by
  obtain ⟨u,v,z,hx,hy⟩ := f
  obtain ⟨t,_,ht⟩ := g
  have hut : u ≤ t := by
    by_contra hn
    obtain ⟨j,hj⟩ : ∃ j, u = t+(j+1) := ⟨u-t-1, by omega⟩
    rw [hj,offset step ht,past step hw] at hx
    contradiction
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hut
  exact ⟨v+k,(offset step hy k).trans ((offset step hx k).symm.trans ht)⟩

variable (R : Rules step C H) (inj : Function.Injective H)
include R in
/-- One of two compulsory events, without any assumption on earlier visits. -/
theorem fork {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    (HasPair p q → reaches step (C p q) (C (p+q) 2)) ∧
    (¬HasPair p q → reaches step (C p q) (H (p+q))) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases h : p = 1
    · subst p
      constructor
      · rintro ⟨i,hi,hj,_⟩
        omega
      · intro _
        rw [Nat.add_comm 1]
        exact R.last q hq
    have hp' : 2 ≤ p := by omega
    by_cases b : p.Prime ∧ q.Prime
    · exact ⟨fun _ => R.both p q hp' hq b, fun e =>
        (e ⟨p,hp',le_rfl,b.1,by simpa using b.2⟩).elim⟩
    have d := R.miss p q hp' hq b
    have w := @ih (p-1) (by omega) (q+1) (by omega) (by omega)
    have sum : p-1+(q+1) = p+q := by omega
    have eq : HasPair (p-1) (q+1) ↔ HasPair p q := by
      unfold HasPair
      rw [sum]
      constructor
      · rintro ⟨i,hi,hj,ha,hb⟩
        exact ⟨i,hi,by omega,ha,hb⟩
      · rintro ⟨i,hi,hj,ha,hb⟩
        have hn : i ≠ p := by
          rintro rfl
          exact b ⟨ha,by simpa using hb⟩
        exact ⟨i,hi,by omega,ha,hb⟩
    rw [eq,sum] at w
    exact ⟨fun e => trans step d (w.1 e), fun e => trans step d (w.2 e)⟩

include R inj in
/-- On a run starting in a valid pair, a terminal index cannot go backwards. -/
theorem floor_index {p q t n : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (e : run step (C p q) t = some (H n)) : p+q ≤ n := by
  induction t using Nat.strong_induction_on generalizing p q with
  | ind t ih =>
    by_cases b : HasPair p q
    · obtain ⟨u,lt,hu⟩ := shorten step ((fork step C H R hp hq).1 b) e (R.halt n)
      have h := @ih u lt (p+q) 2 (by omega) (by decide) hu
      omega
    obtain ⟨u,_,hu⟩ := shorten step ((fork step C H R hp hq).2 b) e (R.halt n)
    cases u with
    | zero => exact le_of_eq (inj (Option.some.inj hu))
    | succ j => rw [past step (R.halt _) j] at hu; contradiction

include R inj in
private theorem no_cross {p q a b : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (eq : p+q = a+b)
    (h1 : ¬HasPair p q) (h2 : HasPair a b)
    (m : Meet step (C p q) (C a b)) : False := by
  obtain ⟨_,e⟩ := follow step m ((fork step C H R hp hq).2 h1) (R.halt _)
  obtain ⟨_,_,ht⟩ := shorten step ((fork step C H R ha hb).1 h2) e (R.halt _)
  have := floor_index step C H R inj (by omega) (by decide) ht
  omega

include R inj in
/-- Exact criterion on a diagonal. Equality of times is never required. -/
theorem meet_iff {p q a b : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (eq : p+q = a+b) :
    Meet step (C p q) (C a b) ↔ (HasPair p q ↔ HasPair a b) := by
  constructor
  · intro m
    have mr : Meet step (C a b) (C p q) := by
      obtain ⟨u,v,z,h1,h2⟩ := m
      exact ⟨v,u,z,h2,h1⟩
    exact ⟨fun e => Classical.byContradiction (fun f =>
      no_cross step C H R inj ha hb hp hq eq.symm f e mr),
      fun e => Classical.byContradiction (fun f =>
      no_cross step C H R inj hp hq ha hb eq f e m)⟩
  · intro h
    have A := fork step C H R hp hq
    have B := fork step C H R ha hb
    rw [eq] at A
    by_cases s : HasPair p q
    · obtain ⟨u,_,hu⟩ := A.1 s
      obtain ⟨v,_,hv⟩ := B.1 (h.mp s)
      exact ⟨u,v,_,hu,hv⟩
    · obtain ⟨u,_,hu⟩ := A.2 s
      obtain ⟨v,_,hv⟩ := B.2 (mt h.mpr s)
      exact ⟨u,v,_,hu,hv⟩

include R inj in
theorem first_pair_barrier {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : ¬HasPair (p-1) (q+1)) : ¬Meet step (C p q) (C (p-1) (q+1)) := by
  have h := hp.two_le
  have j := hq.two_le
  intro m
  exact hl ((meet_iff step C H R inj (by omega) j (by omega) (by omega)
    (by omega)).mp m |>.mp ⟨p,h,le_rfl,hp,by simpa using hq⟩)

#print axioms meet_iff
#print axioms first_pair_barrier
end PrimeRows
