import ExactPeriod

namespace Abuku
open PowerCuts

private theorem mask_at_multiple {q k d y : Nat}
    (hq : 2^k ∣ q) (hr : d+1 ≤ q) (hd : d < 2^k) (hy : y < 2^k) :
    y &&& (q-(d+1)) = 0 ↔ y &&& d = y := by
  let P := 2^k
  obtain ⟨c,hc⟩ := hq
  have hcpos : 0<c := by
    cases c with
    | zero => simp at hc; omega
    | succ => omega
  have split : q-(d+1) = P*(c-1)+(P-(d+1)) := by
    have hm : P*(c-1)+P=q := by
      rw [← Nat.mul_succ, show (c-1).succ=c by omega]
      exact hc.symm
    omega
  have mod_eq : (q-(d+1))%2^k = 2^k-(d+1) := by
    rw [split, show P*(c-1)+(P-(d+1))=(P-(d+1))+P*(c-1) by omega]
    change ((P-(d+1))+P*(c-1))%P = P-(d+1)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hsmall : y &&& (q-(d+1)) < 2^k := lt_of_le_of_lt Nat.and_le_left hy
  have hx : y &&& (q-(d+1)) = y &&& (2^k-(d+1)) := by
    have hh : (y &&& (q-(d+1))) % 2^k = (y%2^k &&& (q-(d+1))%2^k) :=
      Nat.and_mod_two_pow
    simpa only [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hy, mod_eq] using hh
  rw [hx]
  constructor <;> intro h <;> apply Nat.eq_of_testBit_eq <;> intro i
  · have e := congrArg (fun z : Nat => z.testBit i) h
    simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow_sub_succ hd] at e
    by_cases hi : i<k
    · simp only [hi, decide_true, Bool.true_and] at e
      cases a : y.testBit i <;> cases b : d.testBit i <;> simp_all
    · have hb : y.testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : k≤i)))
      simp [hb]
  · have e := congrArg (fun z : Nat => z.testBit i) h
    simp only [Nat.testBit_and] at e
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_succ hd, Nat.zero_testBit]
    cases a : y.testBit i <;> cases b : d.testBit i <;> simp_all

private theorem end_count {q k t d a : Nat} (hq : 2^k ∣ q) (hQ : 4≤q)
    (ht : t < 2^k) (ht' : 3≤t) (hd : d<4) :
    pairCount t a (q-(d+1)) =
      prefixCount (fun y => if y &&& d=y ∧ (t-y) &&& a=0 then 1 else 0) 4 := by
  unfold pairCount
  rw [middle_count_symm, show t+1=4+(t-3) by omega, prefix_split]
  have hz : prefixCount (fun i => hit t (q-(d+1)) a (4+i)) (t-3) = 0 := by
    apply prefix_zero
    intro i hi
    have hm := mask_at_multiple hq (by omega : d+1≤q) (by omega : d<2^k)
      (by omega : 4+i<2^k)
    have hn : ¬ ((4+i) &&& d = 4+i) := by
      have hle : (4+i) &&& d ≤ d := Nat.and_le_right
      omega
    simp [hit,hm,hn]
  rw [hz, Nat.add_zero]
  apply prefix_congr
  intro i hi
  have hm := mask_at_multiple hq (by omega : d+1≤q) (by omega : d<2^k)
    (by omega : i<2^k)
  simp [hit, show i≤t by omega, hm]

theorem odd_multiple_rejected (q k t : Nat) (hq : 2^k ∣ q) (hQ : 4≤q)
    (ht : t+1 < 2^k) (ht' : 3≤t) (ho : t%2=1) :
    threeRunTest t 2 q = false := by
  have hP : 4≤2^k := by omega
  have cnt (d a : Nat) (hd : d<4) := end_count (a:=a) hq hQ (by omega) ht' hd
  have i30 : pairCount t 1 (q-4)=2 := by
    rw [cnt 3 1 (by decide)]
    simp [prefixCount, show (t-1)%2=0 by omega, show (t-2)%2=1 by omega,
      show (t-3)%2=0 by omega, ho]
  have i20 : pairCount t 1 (q-3)=0 := by
    rw [cnt 2 1 (by decide)]
    simp [prefixCount, show (t-2)%2=1 by omega, ho]
  have i10 : pairCount t 1 (q-2)=1 := by
    rw [cnt 1 1 (by decide)]
    simp [prefixCount, show (t-1)%2=0 by omega, ho]
  have i00 : pairCount t 1 (q-1)=0 := by
    rw [cnt 0 1 (by decide)]
    simp [prefixCount, ho]
  have i21 : pairCount t 0 (q-3)=2 := by rw [cnt 2 0 (by decide)]; simp [prefixCount]
  have i11 : pairCount t 0 (q-2)=2 := by rw [cnt 1 0 (by decide)]; simp [prefixCount]
  have i01 : pairCount t 0 (q-1)=1 := by rw [cnt 0 0 (by decide)]; simp [prefixCount]
  have step (a b : Nat) : threeRunTest t (a+1) (b+1) =
      (((if threeRunTest t a (b+1) then 1 else 0) + pairCount t a b +
        (if threeRunTest t (a+1) b then 1 else 0)) == 1) := by
    rw [threeRunTest]; rfl
  have reject (a b : Nat) (h : pairCount t a b=2) :
      threeRunTest t (a+1) (b+1)=false := by
    rw [step,h]
    split <;> split <;> decide
  have h1 : threeRunTest t 2 (q-3)=false := by
    rw [show q-3=q-4+1 by omega]
    exact reject 1 (q-4) i30
  have h2 : threeRunTest t 1 (q-2)=false := by
    rw [show q-2=q-3+1 by omega]
    exact reject 0 (q-3) i21
  have h3 : threeRunTest t 1 (q-1)=false := by
    rw [show q-1=q-2+1 by omega]
    exact reject 0 (q-2) i11
  have h4 : threeRunTest t 2 (q-2)=false := by
    rw [show q-2=q-3+1 by omega, step, ← show q-2=q-3+1 by omega, h1,h2,i20]
    rfl
  have h5 : threeRunTest t 2 (q-1)=true := by
    rw [show q-1=q-2+1 by omega, step, ← show q-1=q-2+1 by omega, h3,h4,i10]
    rfl
  have h6 : threeRunTest t 0 q=false := by
    rw [show q=q-1+1 by omega, threeRunTest]
    have e := mask_at_multiple hq (by omega : 0+1≤q) (by omega : 0<2^k)
      (by omega : t+1<2^k)
    simp [beq_eq_false_iff_ne,e, show t+1≠0 by omega]
  have h7 : threeRunTest t 1 q=true := by
    rw [show q=q-1+1 by omega, step, ← show q=q-1+1 by omega, h6,h3,i01]
    rfl
  rw [show q=q-1+1 by omega, step, ← show q=q-1+1 by omega, h7,h5,i00]
  rfl

theorem odd_no_rightPeriod (m p : Nat) (hm : 5≤m) (ho : m%2=1) (hp : 0<p) :
    ¬ RightPeriod m p := by
  intro h
  let k := (m-1).log2
  have hn : m-1 ≠ 0 := by omega
  have hl : 2^k≤m-1 := Nat.log2_self_le hn
  have hh : m-1<2^(k+1) := (Nat.log2_lt hn).mp (by change k<k+1; omega)
  have hd := rightPeriod_dvd m k p (by omega) (by omega) h
  have hpl := Nat.le_of_dvd hp hd
  have e : m-2+2=m := by omega
  have hf := odd_multiple_rejected p (k+1) (m-2) hd (by omega) (by omega) (by omega) (by omega)
  have htrue : threeRunTest (m-2) 2 0 = true := by
    rw [threeRunTest]
    simp [show ((m-2+1):Nat)%2=0 by omega]
  rw [threeRunTest_correct, e] at hf htrue
  have hp' := h 2 0
  simp [hf, htrue] at hp'

#print axioms odd_no_rightPeriod

private theorem three_cut_count (a b : Nat) :
    pairCount 1 a b = (if a%2=0 then 1 else 0)+(if b%2=0 then 1 else 0) := by
  rw [show 1=2*0+1 by decide, pairCount, count_odd_sum]
  simp [prefixCount, hit]

private theorem three_step (a b : Nat) :
    threeRunTest 1 (a+1) (b+1) =
      (((if threeRunTest 1 a (b+1) then 1 else 0) + pairCount 1 a b +
        (if threeRunTest 1 (a+1) b then 1 else 0)) == 1) := by
  rw [threeRunTest]; rfl

private theorem three_odd_odd (a b : Nat) :
    threeRunTest 1 (2*a+1) (2*b+1) = false := by
  rw [three_step, three_cut_count]
  simp only [show (2*a)%2=0 by omega, show (2*b)%2=0 by omega, if_true]
  split <;> split <;> decide

private theorem three_odd_even (a b : Nat) (hb : 0<b) :
    threeRunTest 1 (2*a+1) (2*b) = !threeRunTest 1 (2*a) (2*b) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  rw [show 2*b.succ=2*b+1+1 by omega, three_step, three_cut_count, three_odd_odd]
  simp only [show (2*a)%2=0 by omega, show (2*b+1)%2=1 by omega,
    if_true, Nat.one_ne_zero, if_false, Nat.add_zero]
  cases h : threeRunTest 1 (2*a) (2*b+1+1) <;> simp [h]

/-- The even-even subgrid for middle length three satisfies Pascal's
    recurrence in Boolean XOR. -/
theorem middle_three_pascal (a b : Nat) :
    threeRunTest 1 (2*(a+1)) (2*(b+1)) =
      Bool.xor (threeRunTest 1 (2*a) (2*(b+1))) (threeRunTest 1 (2*(a+1)) (2*b)) := by
  rw [show 2*(a+1)=2*a+1+1 by omega, show 2*(b+1)=2*b+1+1 by omega,
    three_step, three_cut_count]
  simp only [show (2*a+1)%2=1 by omega, show (2*b+1)%2=1 by omega,
    Nat.one_ne_zero, if_false, Nat.add_zero]
  have h₁ := three_odd_even a (b+1) (by omega)
  have h₂ := three_odd_even b (a+1) (by omega)
  rw [threeRunTest_symm 1 (2*b+1) (2*(a+1)), threeRunTest_symm 1 (2*b) (2*(a+1))] at h₂
  simp only [show 2*(a+1)=2*a+1+1 by omega, show 2*(b+1)=2*b+1+1 by omega] at h₁ h₂
  rw [h₁,h₂]
  cases threeRunTest 1 (2*a) (2*b+1+1) <;> cases threeRunTest 1 (2*a+1+1) (2*b) <;> rfl

#print axioms middle_three_pascal

private theorem three_axis (a : Nat) :
    threeRunTest 1 (2*a) 0 = (((a+1) &&& 1) == 0) := by
  cases a with
  | zero => rw [threeRunTest]; rfl
  | succ a =>
    rw [show 2*a.succ=2*a+1+1 by omega, threeRunTest]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Nat.and_one_is_mod]
    have h₁ := Nat.and_div_two (a:=2*a+1) (b:=2)
    have h₂ := Nat.and_mod_two_eq_one (a:=2*a+1) (b:=2)
    rw [show (2*a+1)/2=a by omega] at h₁
    simp only [show (2:Nat)%2=0 by decide, Nat.zero_ne_one, and_false, iff_false] at h₂
    norm_num at h₁
    change (2*a+1) &&& 2 = 0 ↔ (a+2)%2=0
    omega

theorem middle_three_even_formula (a b : Nat) :
    threeRunTest 1 (2*a) (2*b) = (((a+1) &&& (b+1)) == 0) := by
  cases a with
  | zero =>
    rw [show 2*0=0 by omega, threeRunTest_symm, three_axis, Nat.and_comm]
  | succ a =>
    cases b with
    | zero => simpa using three_axis a.succ
    | succ b =>
      rw [middle_three_pascal, middle_three_even_formula a (b+1),
        middle_three_even_formula (a+1) b]
      apply Bool.eq_iff_iff.mpr
      have h := pascal_dis (a+1) (b+1)
      simp only [beq_iff_eq]
      by_cases x : (a+1) &&& (b+1+1) = 0 <;>
        by_cases y : (a+1+1) &&& (b+1) = 0 <;>
        simp_all [Bool.xor]
termination_by a+b

theorem three_no_rightPeriod (p : Nat) (hp : 0<p) : ¬ RightPeriod 3 p := by
  intro h
  have hd : 4 ∣ p := rightPeriod_dvd 3 1 p (by decide) (by decide) h
  obtain ⟨q,rfl⟩ := hd
  let r := 2*q
  have hr : 2≤r := by dsimp [r]; omega
  have hpar : r%2=0 := by simp [r]
  have hmask : r &&& (r+1) = r := by
    have h₁ := Nat.and_div_two (a:=r) (b:=r+1)
    have h₂ := Nat.and_mod_two_eq_one (a:=r) (b:=r+1)
    rw [show (r+1)/2=r/2 by omega, Nat.and_self] at h₁
    omega
  have e := h (2*(r-1)) 0
  have er : 4*q=2*r := by dsimp [r]; omega
  simp only [Nat.zero_add] at e
  rw [er, ← threeRunTest_correct 1 (2*(r-1)) (2*r),
    ← threeRunTest_correct 1 (2*(r-1)) 0] at e
  rw [middle_three_even_formula, ← show 2*0=0 by omega,
    middle_three_even_formula, show r-1+1=r by omega] at e
  simp [hmask, show r≠0 by omega, hpar] at e

#print axioms middle_three_even_formula
#print axioms three_no_rightPeriod

/-- Every odd middle run of length at least three has no positive common
    horizontal period. -/
theorem odd_middle_no_positive_period (m p : Nat) (hm : 3≤m) (ho : m%2=1)
    (hp : 0<p) : ¬ RightPeriod m p := by
  by_cases h : m=3
  · subst m
    exact three_no_rightPeriod p hp
  · exact odd_no_rightPeriod m p (by omega) ho hp

#print axioms odd_middle_no_positive_period
end Abuku
