import ArbitraryMiddle

namespace Abuku
open PowerCuts

def DependsOnSum (m : Nat) : Prop :=
  ∀ a b c d : Nat, 0 < a → 0 < b → 0 < c → 0 < d → a+b=c+d →
    isUlam (threeBlock a m b) = isUlam (threeBlock c m d)

private theorem prefix_ge_hit {f : Nat → Nat} {i n : Nat} (h : i < n) :
    f i ≤ prefixCount f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prefixCount]
    by_cases hi : i < n
    · have := ih hi
      omega
    · have : i = n := by omega
      subst i
      omega

private theorem hit_at_end (t b : Nat) : hit t 0 b t = 1 := by simp [hit]

private theorem two_hits {t b y : Nat} (hy : 0 < y) (hlt : y ≤ t) (hd : y &&& b = 0) :
    2 ≤ prefixCount (hit t 0 b) (t+1) := by
  have hx : t-y < t := by omega
  have hh : hit t 0 b (t-y) = 1 := by
    simp [hit, show t-y ≤ t by omega, show t-(t-y)=y by omega, hd]
  have hh' := prefix_ge_hit (f:=hit t 0 b) hx
  rw [prefixCount, hit_at_end, hh] at *
  omega

private theorem edge_rejected_of_two {t b : Nat} (h : 2 ≤ prefixCount (hit t 0 b) (t+1)) :
    isUlam (threeBlock 1 (t+2) (b+1)) = false := by
  cases e : isUlam (threeBlock 1 (t+2) (b+1))
  · rfl
  · have := (arbitrary_middle_iff 0 t b).mp e
    omega

private theorem edge_rejected_of_left {t b : Nat} (h : (t+1) &&& b = 0) :
    isUlam (threeBlock 1 (t+2) (b+1)) = false := by
  have hleft : isUlam (threeBlock 0 (t+2) (b+1)) = true := by
    rw [← threeRunTest_correct, threeRunTest, beq_iff_eq]
    exact h
  cases e : isUlam (threeBlock 1 (t+2) (b+1))
  · rfl
  · have he := (arbitrary_middle_iff 0 t b).mp e
    rw [if_pos hleft] at he
    have hpos := prefix_ge_hit (f := hit t 0 b) (show t < t+1 by omega)
    rw [hit_at_end] at hpos
    omega

private theorem middle_one {t d k : Nat} (ht : t < 2^k) (hd : t &&& d = 0) :
    prefixCount (hit t d (2^k-1)) (t+1) = 1 := by
  rw [prefixCount]
  have z : prefixCount (hit t d (2^k-1)) t = 0 := by
    apply prefix_zero
    intro x hx
    have hp : 0 < (t-x) % 2^k := by
      rw [Nat.mod_eq_of_lt (by omega : t-x < 2^k)]
      omega
    simp [hit, show (t-x) % 2^k ≠ 0 by omega]
  simp [z, hit, hd]

private theorem and_power_zero (x i : Nat) (h : x.testBit i = false) : x &&& 2^i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : i=j
  · subst j; simp [h]
  · simp [Nat.testBit_two_pow, e]

private theorem has_zero_bit {t k : Nat} (ht : t+2 < 2^k) :
    ∃ i, 0 < i ∧ i < k ∧ t.testBit i = false := by
  have hp := Nat.two_pow_pos k
  have hm : t / 2 ≠ (2^k-1)/2 := by
    cases k with
    | zero => simp at ht
    | succ k =>
      rw [pow_succ] at ht ⊢
      omega
  obtain ⟨j,hj⟩ := Nat.ne_implies_bit_diff hm
  rw [Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_two_pow_sub_one] at hj
  by_cases h : j+1 < k
  · exact ⟨j+1, by omega, h, by cases e : t.testBit (j+1) <;> simp_all⟩
  · have hl : t < 2^(j+1) :=
      lt_of_lt_of_le (by omega : t < 2^k) (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show k ≤ j+1 by omega))
    simp [h, Nat.testBit_lt_two_pow hl] at hj

/-- Between consecutive powers, a same-sum pair can be found with one left
    length equal to one and at most 2^(k+1)+2^k+1 outside zeros. -/
theorem bounded_sum_witness (t k : Nat)
    (hl : 2^k < t+2) (hh : t+2 < 2^(k+1)) :
    ∃ a b c : Nat, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b=1+c ∧
      a+b ≤ 2^(k+1)+2^k+1 ∧
      isUlam (threeBlock a (t+2) b) = true ∧
      isUlam (threeBlock 1 (t+2) c) = false := by
  let P := 2^(k+1)
  obtain ⟨i,hi,hik,hbit⟩ := has_zero_bit hh
  let d := 2^i
  have hd : 2 ≤ d := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hi
  have hdk : d ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega)
  have hdp : d < P := by dsimp [P]; rw [pow_succ]; omega
  have hdt : t &&& d = 0 := and_power_zero _ _ hbit
  have ht : 0 < t := by
    by_contra hn
    have : t = 0 := by omega
    subst t
    cases k with
    | zero => simp at hh
    | succ k =>
      rw [pow_succ] at hl
      have := Nat.two_pow_pos k
      omega
  have hprev : isUlam (threeBlock 1 (t+2) (P+d-1)) = false := by
    have he : (P+d-2) % 2 = 0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      dsimp [P,d]
      rw [pow_succ, pow_succ]
      omega
    have hr := edge_rejected_of_two (two_hits (t:=t) (b:=P+d-2) (y:=1)
      (by decide) ht (by rw [Nat.and_comm, Nat.and_one_is_mod]; exact he))
    rw [show P+d-1=P+d-2+1 by omega]
    exact hr
  have hmask : d &&& (P+d-1) = 0 := by
    apply Nat.and_comm d _ |>.trans
    apply and_power_zero
    have he : P+d-1 = 2^i * (2^(k+1-i)) + (d-1) := by
      have hz : 2^i * 2^(k+1-i) = P := by
        rw [← pow_add, show i+(k+1-i)=k+1 by omega]
      omega
    rw [he, Nat.testBit_mul_two_pow_add_eq]
    · simp [show (2^(k+1-i) : Nat) % 2 = 0 by
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k+1-i ≠ 0)
        rw [hj,pow_succ]; omega]
      exact Nat.testBit_lt_two_pow (show d-1 < 2^i by omega)
  have hnow : isUlam (threeBlock 1 (t+2) (P+d)) = false := by
    by_cases h : d ≤ t
    · have hr := edge_rejected_of_two (two_hits (t:=t) (b:=P+d-1) (y:=d) (by omega) h hmask)
      rw [show P+d=P+d-1+1 by omega]
      exact hr
    · have he : t+1 = d := by omega
      have hr := edge_rejected_of_left (t:=t) (b:=P+d-1) (by rw [he]; exact hmask)
      rw [show P+d=P+d-1+1 by omega]
      exact hr
  cases hleft : isUlam (threeBlock d (t+2) P)
  · cases hright : isUlam (threeBlock (d+1) (t+2) (P-1))
    · have hc := arbitrary_middle_iff d t (P-1)
      rw [show P-1+1=P by omega, hleft, hright] at hc
      have hm := middle_one (d:=d) (k:=k+1) (show t < P by omega) hdt
      have hu : isUlam (threeBlock (d+1) (t+2) P) = true :=
        hc.mpr (by simpa [P] using hm)
      exact ⟨d+1,P,P+d,by omega,by omega,by omega,by omega,by omega,hu,hnow⟩
    · exact ⟨d+1,P-1,P+d-1,by omega,by omega,by omega,by omega,by omega,hright,hprev⟩
  · exact ⟨d,P,P+d-1,by omega,by omega,by omega,by omega,by omega,hleft,hprev⟩

private theorem no_sum_dependence_between (t k : Nat)
    (hl : 2^k < t+2) (hh : t+2 < 2^(k+1)) : ¬ DependsOnSum (t+2) := by
  obtain ⟨a,b,c,ha,hb,hc,hs,_,hyes,hno⟩ := bounded_sum_witness t k hl hh
  intro H
  have he := H a b 1 c ha hb (by decide) hc hs
  rw [hyes,hno] at he
  cases he

/-- The sum of the two outer lengths determines membership precisely at
    powers of two, for middle lengths at least two. -/
theorem dependsOnSum_iff_power_two (m : Nat) (hm : 2 ≤ m) :
    DependsOnSum m ↔ ∃ k : Nat, 0 < k ∧ m = 2^k := by
  constructor
  · intro h
    let k := m.log2
    have hn : m ≠ 0 := by omega
    have hlo : 2^k ≤ m := Nat.log2_self_le hn
    have hhi : m < 2^(k+1) := (Nat.log2_lt hn).mp (by change k < k+1; omega)
    have hk : 0 < k := by
      by_contra hh
      have he : k=0 := by omega
      rw [he] at hhi
      omega
    by_cases he : m = 2^k
    · exact ⟨k,hk,he⟩
    · have h' : m-2+2=m := by omega
      exact False.elim (no_sum_dependence_between (m-2) k (by omega) (by omega)
        (h' ▸ h))
  · rintro ⟨k,hk,rfl⟩ a b c d ha hb hc hd hs
    apply Bool.eq_iff_iff.mpr
    rw [conjecture_four a b k ha hb hk, conjecture_four c d k hc hd hk, hs]

/-- For a middle run of length three, seven outside zeros can give either result. -/
theorem middle_three_equal_sums :
    isUlam (threeBlock 3 3 4) = true ∧ isUlam (threeBlock 1 3 6) = false := by
  decide

#print axioms bounded_sum_witness
#print axioms dependsOnSum_iff_power_two
#print axioms middle_three_equal_sums
end Abuku
