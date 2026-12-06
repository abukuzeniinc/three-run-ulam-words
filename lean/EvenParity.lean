import RunSymmetry

namespace Abuku
open PowerCuts

def middleCutCount (t a b : Nat) := prefixCount (hit t a b) (t+1)

/-- With even t, a mask with low bit one excludes all odd summands. -/
private theorem low_mask_count (t a b : Nat) (ht : t%2=0)
    (h : a%2=1 ∨ b%2=1) :
    middleCutCount t a b = middleCutCount (t/2) (a/2) (b/2) := by
  cases t with
  | zero => simp [middleCutCount, prefixCount, hit]
  | succ t =>
    have he : t+1 = 2*(t/2+1) := by omega
    unfold middleCutCount
    rw [he, count_even_sum]
    have hn : ¬ (a%2=0 ∧ b%2=0) := by omega
    simp [hn, show (2*(t/2+1))/2=t/2+1 by omega, show t/2+1+1=t/2+2 by omega]

private theorem boundary_even_even (t b : Nat) (ht : t%2=0) (hb : b%2=1) :
    threeRunTest t 0 (b+1) = false := by
  rw [threeRunTest]
  have hm := Nat.and_mod_two_eq_one (a:=t+1) (b:=b)
  have hn : (t+1) &&& b ≠ 0 := by omega
  simp [hn]

/-- For an even middle run the entire parity rule reduces to rejection of
    the odd-odd cells. The axes are used through the two-block boundary rule. -/
theorem even_parity_of_odd_odd_below (t : Nat) (ht : t%2=0) (limit : Nat)
    (odd_odd : ∀ a b, a+b < limit → a%2=0 → b%2=0 → threeRunTest t (a+1) (b+1) = false) :
    ∀ a b, a+b < limit → threeRunTest t (a+1) (b+1) =
      ((a%2 != b%2) && (middleCutCount t a b == 1)) := by
  intro a b hbound
  generalize hn : a+b=n at hbound ⊢
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    have low (x y : Nat) (h : x%2=1 ∨ y%2=1) :=
      low_mask_count t x y ht h
    have mixed (x y : Nat) (hs : x+y=n) (hx : x%2=0) (hy : y%2=1) :
        threeRunTest t (x+1) (y+1) = (middleCutCount t x y == 1) := by
      have left : threeRunTest t x (y+1) = false := by
        cases x with
        | zero => exact boundary_even_even t y ht hy
        | succ x =>
          have h := ih (x+y) (by omega) x y rfl (by omega)
          have hx₁ : x%2=1 := by omega
          simpa [hx₁,hy] using h
      obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
      have hy₀ : y%2=0 := by omega
      have right := odd_odd x y (by omega) hx hy₀
      rw [threeRunTest]
      simp [left,right,middleCutCount]
    by_cases ha : a%2=0
    · by_cases hb : b%2=0
      · simp [ha, hb, odd_odd a b (by omega) ha hb]
      · have hb₁ : b%2=1 := by omega
        simpa [ha,hb₁] using mixed a b (by omega) ha hb₁
    · have ha₁ : a%2=1 := by omega
      by_cases hb : b%2=0
      · rw [threeRunTest_symm t (a+1) (b+1), mixed b a (by omega) hb ha₁]
        unfold middleCutCount
        rw [middle_count_symm t b a]
        simp [ha₁,hb]
      · have hb₁ : b%2=1 := by omega
        obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        have ha₀ : a%2=0 := by omega
        have hb₀ : b%2=0 := by omega
        have left := ih (a+(b+1)) (by omega) a (b+1) rfl (by omega)
        have right := ih ((a+1)+b) (by omega) (a+1) b rfl (by omega)
        simp only [ha₀,hb₀,ha₁,hb₁] at left right
        simp at left right
        have hl : middleCutCount t a (b+1) = middleCutCount t (a+1) (b+1) := by
          rw [low _ _ (Or.inr hb₁), low _ _ (Or.inr hb₁),
            show a/2=(a+1)/2 by omega]
        have hr : middleCutCount t (a+1) b = middleCutCount t (a+1) (b+1) := by
          rw [low _ _ (Or.inl ha₁), low _ _ (Or.inl ha₁),
            show b/2=(b+1)/2 by omega]
        rw [hl] at left
        rw [hr] at right
        rw [threeRunTest, left, right]
        simp only [ha₁,hb₁,bne_self_eq_false,Bool.false_and]
        change (((if middleCutCount t (a+1) (b+1) == 1 then 1 else 0) +
          middleCutCount t (a+1) (b+1) +
          (if middleCutCount t (a+1) (b+1) == 1 then 1 else 0)) == 1) = false
        by_cases e : middleCutCount t (a+1) (b+1) = 1 <;> simp [e]

theorem even_parity_of_odd_odd (t : Nat) (ht : t%2=0)
    (odd_odd : ∀ a b, a%2=0 → b%2=0 → threeRunTest t (a+1) (b+1) = false)
    (a b : Nat) : threeRunTest t (a+1) (b+1) =
      ((a%2 != b%2) && (middleCutCount t a b == 1)) :=
  even_parity_of_odd_odd_below t ht (a+b+1) (fun x y _ => odd_odd x y) a b (by omega)

#print axioms even_parity_of_odd_odd

theorem even_period_of_odd_odd (t k : Nat) (ht : t+1 < 2^k) (he : t%2=0)
    (odd_odd : ∀ a b, a%2=0 → b%2=0 → threeRunTest t (a+1) (b+1) = false) :
    ∀ a b, threeRunTest t a b = residueTable t k a b := by
  have hk : 0 < k := by
    cases k <;> simp_all
  have hP : (2^k : Nat)%2=0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [pow_succ]
    omega
  have hPpos := Nat.two_pow_pos k
  apply even_period_of_previous t k ht he
  intro b
  have hlen : 2^k-2+1=2^k-1 := by omega
  have ha : (2^k-2)%2=0 := by omega
  rw [← hlen, even_parity_of_odd_odd t he odd_odd, ha]
  by_cases hb : b%2=1
  · have hc : middleCutCount t (2^k-2) b = (if t &&& b=0 then 1 else 0) := by
      unfold middleCutCount
      rw [show t+1=1+t by omega, prefix_split]
      have tail : prefixCount (fun i => hit t (2^k-2) b (1+i)) t = 0 := by
        apply prefix_zero
        intro i hi
        unfold hit
        apply if_neg
        rintro ⟨_, hx, hy⟩
        have hym := Nat.and_mod_two_eq_one (a:=t-(1+i)) (b:=b)
        have hxEven : (1+i)%2=0 := by omega
        have hxFull : (1+i) &&& (2^k-1) = 1+i :=
          Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
        have div₁ := Nat.and_div_two (a:=1+i) (b:=2^k-1)
        have div₂ := Nat.and_div_two (a:=1+i) (b:=2^k-2)
        rw [show (2^k-1)/2=(2^k-2)/2 by omega, hxFull] at div₁
        rw [hx] at div₂
        omega
      rw [tail]
      simp [prefixCount, hit]
    rw [hc]
    by_cases h : t &&& b = 0 <;> simp [hb,h]
  · have h : b%2=0 := by omega
    simp [h]

#print axioms even_period_of_odd_odd
end Abuku
