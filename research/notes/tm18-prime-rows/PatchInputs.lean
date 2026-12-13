import PatchTests
import Mathlib.Data.Fintype.Fin
namespace PortCheck
open GoldbachPartial
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
def patch (y q : ℕ) : Program := fun s b =>
  match s.val with
  | 0 => if b then 1 else 33
  | 1 => if b then 7 else 42
  | 2 => if b then 10 else 48
  | 3 => if b then 10 else 72
  | 4 => if b then 17 else 61
  | 5 => if b then 21 else 37
  | 6 => if b then 26 else 49
  | 7 => if b then 0 else 29
  | 8 => if b then 46 else 6
  | 9 => if b then 65 else 17
  | 10 => if b then 55 else 63
  | 11 => if b then 47 else 27
  | 12 => if b then 15 else 28
  | 13 => if b then 54 else 10
  | 14 => if b then 50 else 36
  | 15 => if b then 20 else 58
  | 16 => if b then y else 68
  | _ => if b then 22 else q

/-- Agreement except for any or both of the two specified commands. -/
def Keeps (m : Machine 18) : Prop := ∀ (s : S) (b : Bool),
  (s,b) ≠ (16,true) → (s,b) ≠ (17,false) →
  atSlot m s b = atSlot Restoring.T s b

theorem old : Realizes Restoring.T (patch 73 73) := by
  intro s b
  fin_cases s <;> cases b <;> first | exact fun _ => rfl | exact fun h => False.elim (h rfl)

theorem realize {m : Machine 18} (h : Keeps m) (y q : ℕ)
    (hy : y ≠ 73 → (m 16).2 = decode y) (hq : q ≠ 73 → (m 17).1 = decode q) :
    Realizes m (patch y q) := by
  intro s b
  by_cases a : (s,b) = (16,true)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    exact hy
  by_cases c : (s,b) = (17,false)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj c
    exact hq
  have he : patch y q s b = patch 73 73 s b := by
    fin_cases s <;> cases b <;>
      first | rfl | exact (a rfl).elim | exact (c rfl).elim
  rw [h s b a c,he]
  exact old s b

theorem RealCodes (a : Option (Move 18)) : ∃ k : Fin 73, a = decode k.val := by
  cases a with
  | none => exact ⟨72,rfl⟩
  | some v =>
    rcases v with ⟨b,d,q⟩
    refine ⟨⟨q.val*4 + d.toNat*2 + b.toNat,
        by have := q.isLt; cases b <;> cases d <;> simp <;> omega⟩,?_⟩
    fin_cases q <;> cases b <;> cases d <;> rfl

structure Laws (m : Machine 18) (z : S) : Prop where
  rules : pairRules m 14
  boundary : ∀ q : ℕ, 2 ≤ q → reaches m (pair 14 1 q) (output z (q+1))
  halt : ∀ n : ℕ, step m (output z n) = none

lemma inherit_out {m : Machine 18} {z : S} {x y : Config 18} {n : ℕ} (h : reaches m x y)
    (e : Must m z y n) : Must m z x n := by
  obtain ⟨i,_,f⟩ := h
  obtain ⟨j,g⟩ := e
  refine ⟨i+j,?_⟩
  rw [run_add,f,Option.bind_some,g]

def site (j : Fin 20) : Box × ℕ :=
  match j.val with
  | 0 => ⟨(point 16 10 15),6⟩
  | 1 => ⟨(point 16 26 15),11⟩
  | 2 => ⟨(point 16 0 975),11⟩
  | 3 => ⟨(point 16 21 47),8⟩
  | 4 => ⟨(point 16 53 47),11⟩
  | 5 => ⟨(point 16 0 4047),11⟩
  | 6 => ⟨(point 16 122 15),11⟩
  | 7 => ⟨(point 16 1 1967),11⟩
  | 8 => ⟨(point 16 43 111),10⟩
  | 9 => ⟨(point 16 175 47),11⟩
  | 10 => ⟨(point 16 107 111),11⟩
  | 11 => ⟨(point 16 0 16335),11⟩
  | 12 => ⟨(point 16 245 47),11⟩
  | 13 => ⟨(point 16 1 8111),11⟩
  | 14 => ⟨(point 16 506 15),11⟩
  | 15 => ⟨(point 16 3 3951),11⟩
  | 16 => ⟨(point 16 15 943),11⟩
  | 17 => ⟨(point 16 87 239),12⟩
  | 18 => ⟨(point 16 431 47),12⟩
  | _ => ⟨(point 16 0 32719),12⟩


private lemma zero_digit (n : ℕ) : digit 0 n = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private lemma zero_above (d r k : ℕ) (h : d ≤ k) (a : r < 2^d) : digit r k = false := by
  induction d generalizing r k with
  | zero =>
    simp at a
    rw [show r=0 by omega,zero_digit]
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ] at a
      exact ih (r/2) k (by omega) (by omega)

private theorem pair_2_4 : (point 14 0 503).cfg 0 0 = pair 14 2 4 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 503 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 2) ∨
      (2+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 2+4+2))
    by_cases a : k < 9
    · interval_cases k <;> decide
    · rw [zero_above 9 503 k (by omega) (by decide)]
      simp;omega

private theorem pair_3_4 : (point 14 0 1007).cfg 0 0 = pair 14 3 4 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 1007 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 3) ∨
      (3+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 3+4+2))
    by_cases a : k < 10
    · interval_cases k <;> decide
    · rw [zero_above 10 1007 k (by omega) (by decide)]
      simp;omega

private theorem pair_4_3 : (point 14 0 991).cfg 0 0 = pair 14 4 3 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 991 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 4) ∨
      (4+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 4+3+2))
    by_cases a : k < 10
    · interval_cases k <;> decide
    · rw [zero_above 10 991 k (by omega) (by decide)]
      simp;omega

private theorem pair_2_6 : (point 14 0 2039).cfg 0 0 = pair 14 2 6 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 2039 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 2) ∨
      (2+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 2+6+2))
    by_cases a : k < 11
    · interval_cases k <;> decide
    · rw [zero_above 11 2039 k (by omega) (by decide)]
      simp;omega

private theorem pair_3_6 : (point 14 0 4079).cfg 0 0 = pair 14 3 6 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 4079 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 3) ∨
      (3+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 3+6+2))
    by_cases a : k < 12
    · interval_cases k <;> decide
    · rw [zero_above 12 4079 k (by omega) (by decide)]
      simp;omega

private theorem pair_4_5 : (point 14 0 4063).cfg 0 0 = pair 14 4 5 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 4063 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 4) ∨
      (4+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 4+5+2))
    by_cases a : k < 12
    · interval_cases k <;> decide
    · rw [zero_above 12 4063 k (by omega) (by decide)]
      simp;omega

private theorem pair_5_4 : (point 14 0 4031).cfg 0 0 = pair 14 5 4 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 4031 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 5) ∨
      (5+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 5+4+2))
    by_cases a : k < 12
    · interval_cases k <;> decide
    · rw [zero_above 12 4031 k (by omega) (by decide)]
      simp;omega

private theorem pair_6_3 : (point 14 0 3967).cfg 0 0 = pair 14 6 3 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 3967 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 6) ∨
      (6+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 6+3+2))
    by_cases a : k < 12
    · interval_cases k <;> decide
    · rw [zero_above 12 3967 k (by omega) (by decide)]
      simp;omega

private theorem pair_2_8 : (point 14 0 8183).cfg 0 0 = pair 14 2 8 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 8183 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 2) ∨
      (2+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 2+8+2))
    by_cases a : k < 13
    · interval_cases k <;> decide
    · rw [zero_above 13 8183 k (by omega) (by decide)]
      simp;omega

private theorem pair_2_9 : (point 14 0 16375).cfg 0 0 = pair 14 2 9 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 16375 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 2) ∨
      (2+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 2+9+2))
    by_cases a : k < 14
    · interval_cases k <;> decide
    · rw [zero_above 14 16375 k (by omega) (by decide)]
      simp;omega

private theorem pair_3_8 : (point 14 0 16367).cfg 0 0 = pair 14 3 8 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 16367 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 3) ∨
      (3+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 3+8+2))
    by_cases a : k < 14
    · interval_cases k <;> decide
    · rw [zero_above 14 16367 k (by omega) (by decide)]
      simp;omega

private theorem pair_4_7 : (point 14 0 16351).cfg 0 0 = pair 14 4 7 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 16351 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 4) ∨
      (4+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 4+7+2))
    by_cases a : k < 14
    · interval_cases k <;> decide
    · rw [zero_above 14 16351 k (by omega) (by decide)]
      simp;omega

private theorem pair_5_6 : (point 14 0 16319).cfg 0 0 = pair 14 5 6 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 16319 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 5) ∨
      (5+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 5+6+2))
    by_cases a : k < 14
    · interval_cases k <;> decide
    · rw [zero_above 14 16319 k (by omega) (by decide)]
      simp;omega

private theorem pair_6_5 : (point 14 0 16255).cfg 0 0 = pair 14 6 5 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 16255 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 6) ∨
      (6+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 6+5+2))
    by_cases a : k < 14
    · interval_cases k <;> decide
    · rw [zero_above 14 16255 k (by omega) (by decide)]
      simp;omega

private theorem pair_7_4 : (point 14 0 16127).cfg 0 0 = pair 14 7 4 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 16127 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 7) ∨
      (7+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 7+4+2))
    by_cases a : k < 14
    · interval_cases k <;> decide
    · rw [zero_above 14 16127 k (by omega) (by decide)]
      simp;omega

private theorem pair_8_3 : (point 14 0 15871).cfg 0 0 = pair 14 8 3 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 15871 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 8) ∨
      (8+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 8+3+2))
    by_cases a : k < 14
    · interval_cases k <;> decide
    · rw [zero_above 14 15871 k (by omega) (by decide)]
      simp;omega

private theorem pair_9_2 : (point 14 0 15359).cfg 0 0 = pair 14 9 2 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 15359 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 9) ∨
      (9+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 9+2+2))
    by_cases a : k < 14
    · interval_cases k <;> decide
    · rw [zero_above 14 15359 k (by omega) (by decide)]
      simp;omega

private theorem pair_2_10 : (point 14 0 32759).cfg 0 0 = pair 14 2 10 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 32759 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 2) ∨
      (2+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 2+10+2))
    by_cases a : k < 15
    · interval_cases k <;> decide
    · rw [zero_above 15 32759 k (by omega) (by decide)]
      simp;omega

private theorem pair_3_9 : (point 14 0 32751).cfg 0 0 = pair 14 3 9 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 32751 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 3) ∨
      (3+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 3+9+2))
    by_cases a : k < 15
    · interval_cases k <;> decide
    · rw [zero_above 15 32751 k (by omega) (by decide)]
      simp;omega

private theorem pair_4_8 : (point 14 0 32735).cfg 0 0 = pair 14 4 8 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc k =>
    change digit 0 k = _
    rw [zero_digit];simp [pair]; omega
  | ofNat k =>
    change digit 32735 k = decide ((0 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 4) ∨
      (4+2 ≤ (k:ℤ) ∧ (k:ℤ) ≤ 4+8+2))
    by_cases a : k < 15
    · interval_cases k <;> decide
    · rw [zero_above 15 32735 k (by omega) (by decide)]
      simp;omega

def Forced (m : Machine 18) (z : S) :=
  ∀ j : Fin 20, Must m z ((site j).1.cfg 0 0) (site j).2

theorem forced {m : Machine 18} {z : S} (h : Keeps m) (rules : Laws m z) :
    Forced m z := by
  have P := realize h 73 73 (by simp) (by simp)
  have e1_5 : Must m z (pair 14 1 5) 6 := by
    obtain ⟨t,_,a⟩ := rules.boundary 5 (by decide)
    exact ⟨t,a⟩
  have e2_4 : Must m z (pair 14 2 4) 6 :=
    inherit_out ((rules.rules 2 4 (by decide) (by decide)).2 (by decide)) e1_5
  have e1_10 : Must m z (pair 14 1 10) 11 := by
    obtain ⟨t,_,a⟩ := rules.boundary 10 (by decide)
    exact ⟨t,a⟩
  have e2_9 : Must m z (pair 14 2 9) 11 :=
    inherit_out ((rules.rules 2 9 (by decide) (by decide)).2 (by decide)) e1_10
  have e3_8 : Must m z (pair 14 3 8) 11 :=
    inherit_out ((rules.rules 3 8 (by decide) (by decide)).2 (by decide)) e2_9
  have e4_7 : Must m z (pair 14 4 7) 11 :=
    inherit_out ((rules.rules 4 7 (by decide) (by decide)).2 (by decide)) e3_8
  have e5_6 : Must m z (pair 14 5 6) 11 :=
    inherit_out ((rules.rules 5 6 (by decide) (by decide)).2 (by decide)) e4_7
  have e6_5 : Must m z (pair 14 6 5) 11 :=
    inherit_out ((rules.rules 6 5 (by decide) (by decide)).2 (by decide)) e5_6
  have e7_4 : Must m z (pair 14 7 4) 11 :=
    inherit_out ((rules.rules 7 4 (by decide) (by decide)).2 (by decide)) e6_5
  have e8_3 : Must m z (pair 14 8 3) 11 :=
    inherit_out ((rules.rules 8 3 (by decide) (by decide)).2 (by decide)) e7_4
  have e9_2 : Must m z (pair 14 9 2) 11 :=
    inherit_out ((rules.rules 9 2 (by decide) (by decide)).2 (by decide)) e8_3
  have e7_2 : Must m z (pair 14 7 2) 11 :=
    inherit_out ((rules.rules 7 2 (by decide) (by decide)).1 (by decide)) e9_2
  have e2_5 : Must m z (pair 14 2 5) 11 :=
    inherit_out ((rules.rules 2 5 (by decide) (by decide)).1 (by decide)) e7_2
  have e3_4 : Must m z (pair 14 3 4) 11 :=
    inherit_out ((rules.rules 3 4 (by decide) (by decide)).2 (by decide)) e2_5
  have e4_3 : Must m z (pair 14 4 3) 11 :=
    inherit_out ((rules.rules 4 3 (by decide) (by decide)).2 (by decide)) e3_4
  have e1_7 : Must m z (pair 14 1 7) 8 := by
    obtain ⟨t,_,a⟩ := rules.boundary 7 (by decide)
    exact ⟨t,a⟩
  have e2_6 : Must m z (pair 14 2 6) 8 :=
    inherit_out ((rules.rules 2 6 (by decide) (by decide)).2 (by decide)) e1_7
  have e2_7 : Must m z (pair 14 2 7) 11 :=
    inherit_out ((rules.rules 2 7 (by decide) (by decide)).1 (by decide)) e9_2
  have e3_6 : Must m z (pair 14 3 6) 11 :=
    inherit_out ((rules.rules 3 6 (by decide) (by decide)).2 (by decide)) e2_7
  have e4_5 : Must m z (pair 14 4 5) 11 :=
    inherit_out ((rules.rules 4 5 (by decide) (by decide)).2 (by decide)) e3_6
  have e5_4 : Must m z (pair 14 5 4) 11 :=
    inherit_out ((rules.rules 5 4 (by decide) (by decide)).2 (by decide)) e4_5
  have e6_3 : Must m z (pair 14 6 3) 11 :=
    inherit_out ((rules.rules 6 3 (by decide) (by decide)).2 (by decide)) e5_4
  have e1_9 : Must m z (pair 14 1 9) 10 := by
    obtain ⟨t,_,a⟩ := rules.boundary 9 (by decide)
    exact ⟨t,a⟩
  have e2_8 : Must m z (pair 14 2 8) 10 :=
    inherit_out ((rules.rules 2 8 (by decide) (by decide)).2 (by decide)) e1_9
  have e1_11 : Must m z (pair 14 1 11) 12 := by
    obtain ⟨t,_,a⟩ := rules.boundary 11 (by decide)
    exact ⟨t,a⟩
  have e2_10 : Must m z (pair 14 2 10) 12 :=
    inherit_out ((rules.rules 2 10 (by decide) (by decide)).2 (by decide)) e1_11
  have e3_9 : Must m z (pair 14 3 9) 12 :=
    inherit_out ((rules.rules 3 9 (by decide) (by decide)).2 (by decide)) e2_10
  have e4_8 : Must m z (pair 14 4 8) 12 :=
    inherit_out ((rules.rules 4 8 (by decide) (by decide)).2 (by decide)) e3_9
  intro j
  fin_cases j
  · have eq : (point 14 0 503).cfg 0 0 = pair 14 2 4 := pair_2_4
    rw [← eq] at e2_4
    exact e2_4.walkTo rules.halt P (show walk (patch 73 73) 52 (point 14 0 503)
      = some (point 16 10 15) by decide +kernel)
  · have eq : (point 14 0 1007).cfg 0 0 = pair 14 3 4 := pair_3_4
    rw [← eq] at e3_4
    exact e3_4.walkTo rules.halt P (show walk (patch 73 73) 75 (point 14 0 1007)
      = some (point 16 26 15) by decide +kernel)
  · have eq : (point 14 0 991).cfg 0 0 = pair 14 4 3 := pair_4_3
    rw [← eq] at e4_3
    exact e4_3.walkTo rules.halt P (show walk (patch 73 73) 40 (point 14 0 991)
      = some (point 16 0 975) by decide +kernel)
  · have eq : (point 14 0 2039).cfg 0 0 = pair 14 2 6 := pair_2_6
    rw [← eq] at e2_6
    exact e2_6.walkTo rules.halt P (show walk (patch 73 73) 101 (point 14 0 2039)
      = some (point 16 21 47) by decide +kernel)
  · have eq : (point 14 0 4079).cfg 0 0 = pair 14 3 6 := pair_3_6
    rw [← eq] at e3_6
    exact e3_6.walkTo rules.halt P (show walk (patch 73 73) 124 (point 14 0 4079)
      = some (point 16 53 47) by decide +kernel)
  · have eq : (point 14 0 4063).cfg 0 0 = pair 14 4 5 := pair_4_5
    rw [← eq] at e4_5
    exact e4_5.walkTo rules.halt P (show walk (patch 73 73) 40 (point 14 0 4063)
      = some (point 16 0 4047) by decide +kernel)
  · have eq : (point 14 0 4031).cfg 0 0 = pair 14 5 4 := pair_5_4
    rw [← eq] at e5_4
    exact e5_4.walkTo rules.halt P (show walk (patch 73 73) 171 (point 14 0 4031)
      = some (point 16 122 15) by decide +kernel)
  · have eq : (point 14 0 3967).cfg 0 0 = pair 14 6 3 := pair_6_3
    rw [← eq] at e6_3
    exact e6_3.walkTo rules.halt P (show walk (patch 73 73) 89 (point 14 0 3967)
      = some (point 16 1 1967) by decide +kernel)
  · have eq : (point 14 0 8183).cfg 0 0 = pair 14 2 8 := pair_2_8
    rw [← eq] at e2_8
    exact e2_8.walkTo rules.halt P (show walk (patch 73 73) 182 (point 14 0 8183)
      = some (point 16 43 111) by decide +kernel)
  · have eq : (point 14 0 16375).cfg 0 0 = pair 14 2 9 := pair_2_9
    rw [← eq] at e2_9
    exact e2_9.walkTo rules.halt P (show walk (patch 73 73) 376 (point 14 0 16375)
      = some (point 16 175 47) by decide +kernel)
  · have eq : (point 14 0 16367).cfg 0 0 = pair 14 3 8 := pair_3_8
    rw [← eq] at e3_8
    exact e3_8.walkTo rules.halt P (show walk (patch 73 73) 205 (point 14 0 16367)
      = some (point 16 107 111) by decide +kernel)
  · have eq : (point 14 0 16351).cfg 0 0 = pair 14 4 7 := pair_4_7
    rw [← eq] at e4_7
    exact e4_7.walkTo rules.halt P (show walk (patch 73 73) 40 (point 14 0 16351)
      = some (point 16 0 16335) by decide +kernel)
  · have eq : (point 14 0 16319).cfg 0 0 = pair 14 5 6 := pair_5_6
    rw [← eq] at e5_6
    exact e5_6.walkTo rules.halt P (show walk (patch 73 73) 220 (point 14 0 16319)
      = some (point 16 245 47) by decide +kernel)
  · have eq : (point 14 0 16255).cfg 0 0 = pair 14 6 5 := pair_6_5
    rw [← eq] at e6_5
    exact e6_5.walkTo rules.halt P (show walk (patch 73 73) 89 (point 14 0 16255)
      = some (point 16 1 8111) by decide +kernel)
  · have eq : (point 14 0 16127).cfg 0 0 = pair 14 7 4 := pair_7_4
    rw [← eq] at e7_4
    exact e7_4.walkTo rules.halt P (show walk (patch 73 73) 355 (point 14 0 16127)
      = some (point 16 506 15) by decide +kernel)
  · have eq : (point 14 0 15871).cfg 0 0 = pair 14 8 3 := pair_8_3
    rw [← eq] at e8_3
    exact e8_3.walkTo rules.halt P (show walk (patch 73 73) 170 (point 14 0 15871)
      = some (point 16 3 3951) by decide +kernel)
  · have eq : (point 14 0 15359).cfg 0 0 = pair 14 9 2 := pair_9_2
    rw [← eq] at e9_2
    exact e9_2.walkTo rules.halt P (show walk (patch 73 73) 364 (point 14 0 15359)
      = some (point 16 15 943) by decide +kernel)
  · have eq : (point 14 0 32759).cfg 0 0 = pair 14 2 10 := pair_2_10
    rw [← eq] at e2_10
    exact e2_10.walkTo rules.halt P (show walk (patch 73 73) 303 (point 14 0 32759)
      = some (point 16 87 239) by decide +kernel)
  · have eq : (point 14 0 32751).cfg 0 0 = pair 14 3 9 := pair_3_9
    rw [← eq] at e3_9
    exact e3_9.walkTo rules.halt P (show walk (patch 73 73) 399 (point 14 0 32751)
      = some (point 16 431 47) by decide +kernel)
  · have eq : (point 14 0 32735).cfg 0 0 = pair 14 4 8 := pair_4_8
    rw [← eq] at e4_8
    exact e4_8.walkTo rules.halt P (show walk (patch 73 73) 40 (point 14 0 32735)
      = some (point 16 0 32719) by decide +kernel)

#print axioms forced
end PortCheck
