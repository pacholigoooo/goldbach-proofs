import PrimeRows
import LiftSixStandalone

/-!
# Exact exceptional set and two tests for repairs

The candidate and arbitrary competing machines use the four challenge rules.
In the rejection statements only the *competing* machine is assumed valid.
-/
namespace LiftSixCut
open LocalDualC24 LocalDualC24.ReturnGate.Fold LocalDualC24.ReturnGate.Fold.Lift

def input (p q : ℕ) : Cfg := (0,pair p q)
def target (p q : ℕ) : Cfg :=
  if p.Prime ∧ q.Prime then input (p+q) 2 else input (p-1) (q+1)

theorem exact_scope (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (∃ k, 0 < k ∧ run m (input p q) k = some (target p q)) ↔
    ¬(p = 2 ∧ 6 ≤ q ∧ ¬q.Prime) := by
  constructor
  · rintro ⟨k,_,h⟩ ⟨rfl,h6,nq⟩
    rw [target,ite_eq_right (fun a => nq a.2)] at h
    exact miss _ (by omega) ⟨k,h⟩
  · intro good
    unfold target
    split
    · rename_i primes
      exact pp primes.1 primes.2
    · rename_i other
      apply np _ _ hp hq _ other
      by_cases h : 3 ≤ p
      · exact Or.inl h
      have hp' : p = 2 := by omega
      subst p
      have hn : ¬q.Prime := fun e => other ⟨Nat.prime_two,e⟩
      have : q < 6 := Nat.lt_of_not_ge (fun a => good ⟨rfl,a,hn⟩)
      have a : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases a with rfl|rfl|rfl|rfl
      · exact (hn (by decide)).elim
      · exact (hn (by decide)).elim
      · exact .inr rfl
      · exact (hn (by decide)).elim

theorem lift_35 : Goes m (input 3 5) (input 2 6) := high3 1
theorem lift_57 : Goes m (input 5 7) (input 4 8) := down 1 7

variable {α : Type} {f : α → Option α} {C : ℕ → ℕ → α} {H : ℕ → α}
  (rules : PrimeRows.Rules f C H) (inj : Function.Injective H)

include rules inj in
theorem forbid35 : ¬PrimeRows.Meet f (C 3 5) (C 2 6) := by
  apply PrimeRows.first_pair_barrier f C H rules inj (by decide : Nat.Prime 3)
    (by decide : Nat.Prime 5)
  rintro ⟨i,h1,h2,_,b⟩
  have : i = 2 := by omega
  subst i
  exact (by decide : ¬Nat.Prime (3-1+(5+1)-2)) b

include rules inj in
theorem forbid57 : ¬PrimeRows.Meet f (C 5 7) (C 4 8) := by
  apply PrimeRows.first_pair_barrier f C H rules inj (by decide : Nat.Prime 5)
    (by decide : Nat.Prime 7)
  rintro ⟨i,h1,h2,a,b⟩
  have : i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl|rfl|rfl
  · exact (by decide : ¬Nat.Prime (5-1+(7+1)-2)) b
  · exact (by decide : ¬Nat.Prime (5-1+(7+1)-3)) b
  · exact (by decide : ¬Nat.Prime 4) a

#print axioms exact_scope
#print axioms lift_35
#print axioms lift_57
#print axioms forbid35
#print axioms forbid57
end LiftSixCut
