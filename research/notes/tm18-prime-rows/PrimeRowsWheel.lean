import PrimeRows
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# A prime test is forced on every prime row

Here a row is the predicate that one *input configuration* ever reaches
the adjacent pair of the same sum. Nothing assumes a particular implementation.
-/
namespace PrimeRows
variable {α : Type} (step : α → Option α) (C : ℕ → ℕ → α) (H : ℕ → α)
  (R : Rules step C H) (inj : Function.Injective H)

/-- In this progression every smaller candidate has a proper divisor. -/
theorem isolate {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (d : p.factorial ∣ q-1) :
    ¬HasPair (p-1) (q+1) := by
  rintro ⟨i,hi,hj,_,b⟩
  let m := p+1-i
  have hm : 2 ≤ m := by unfold m; omega
  have hd : m ∣ q-1 :=
    dvd_trans (Nat.dvd_factorial (by omega) (by unfold m; omega)) d
  have hit : m ∣ p-1+(q+1)-i := by
    rw [show p-1+(q+1)-i = q-1+m by unfold m; omega]
    exact dvd_add hd (dvd_refl _)
  have := b.eq_one_or_self_of_dvd m hit
  unfold m at *
  omega

/-- An encounter with the lower neighbor need not occur at the next step. -/
def Down (p q : ℕ) : Prop := reaches step (C p q) (C (p-1) (q+1))

include R inj in
theorem row_test {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (d : p.factorial ∣ q-1) :
    (Down step C p q ↔ ¬ q.Prime) ∧
    (Meet step (C p q) (C (p-1) (q+1)) ↔ ¬ q.Prime) := by
  have one : ¬ q.Prime → Down step C p q :=
    fun f => R.miss _ _ hp.two_le hq (fun a => f a.2)
  have two : Down step C p q → Meet step (C p q) (C (p-1) (q+1)) :=
    fun f => meet_of_reaches step f
  have three : Meet step (C p q) (C (p-1) (q+1)) → ¬ q.Prime :=
    fun m ep => first_pair_barrier step C H R inj hp ep (isolate hp.two_le hq d) m
  exact ⟨⟨fun f => three (two f),one⟩, ⟨three,fun f => two (one f)⟩⟩

include R inj in
/-- Two arbitrarily late inputs in the same residue class, with opposite behavior. -/
theorem break_period {p : ℕ} (hp : p.Prime) (B s : ℕ) (hs : 0 < s) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ p.factorial ∣ q-1 ∧
      ¬Meet step (C p q) (C (p-1) (q+1)) ∧ Down step C p (q+q*s) := by
  obtain ⟨q,hq,gt,hmod⟩ := Nat.exists_prime_gt_modEq_one B (Nat.factorial_ne_zero p)
  have h := hq.two_le
  have d : p.factorial ∣ q-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp hmod.symm
  refine ⟨q,gt,hq,d,fun m => (row_test step C H R inj hp h d).2.mp m hq,?_⟩
  apply R.miss _ _ hp.two_le (by omega)
  rintro ⟨_,f⟩
  rw [show q+q*s = q*(s+1) by rw [Nat.mul_succ,Nat.add_comm]] at f
  exact Nat.not_prime_mul (by omega : q ≠ 1) (by omega : s+1 ≠ 1) f

def PeriodicTail (P : ℕ → Prop) : Prop :=
  ∃ B s : ℕ, 0 < s ∧ ∀ q : ℕ, B ≤ q → (P q ↔ P (q+s))

include R inj in
/-- Exact classification. This does not assume a one-way or bounded-time machine. -/
theorem periodic_iff {p : ℕ} (hp : 2 ≤ p) :
    PeriodicTail (Down step C p) ↔ ¬p.Prime := by
  constructor
  · rintro ⟨B,s,hs,e⟩ prime
    obtain ⟨q,hq,_,_,apart,down⟩ := break_period step C H R inj prime B s hs
    have iter (k : ℕ) : Down step C p q ↔ Down step C p (q+k*s) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul,← Nat.add_assoc]
        exact ih.trans (e _ (by omega))
    exact apart (meet_of_reaches step ((iter q).mpr down))
  · intro hn
    have d (q : ℕ) (h : 2 ≤ q) : Down step C p q :=
      R.miss _ _ hp h (fun a => hn a.1)
    exact ⟨2,1,by decide,fun q h => ⟨fun _ => d _ (by omega),fun _ => d q h⟩⟩

include R inj in
/-- Grafting a finite list of special rows onto a uniform descent cannot work. -/
theorem no_finite_patch (B : ℕ) :
    ¬∀ p q : ℕ, B ≤ p → 2 ≤ p → 2 ≤ q → Down step C p q := by
  intro h
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes B
  obtain ⟨q,_,f,_,apart,_⟩ := break_period step C H R inj pr 0 1 (by decide)
  exact apart (meet_of_reaches step (h p q hp pr.two_le f.two_le))

#print axioms row_test
#print axioms periodic_iff
#print axioms no_finite_patch
end PrimeRows
