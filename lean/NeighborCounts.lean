import EvenParity

namespace Abuku
open PowerCuts

def pairCount (s a b : Nat) := prefixCount (hit s a b) (s+1)
def priorCount (s a b : Nat) := if s=0 then 0 else pairCount (s-1) a b
def previousMask (k a : Nat) := if a=0 then 2^k-1 else a-1

private theorem pair_zero (a b : Nat) : pairCount 0 a b = 1 := by
  simp [pairCount, prefixCount, hit]

private theorem pair_odd (s a b : Nat) :
    pairCount (2*s+1) a b =
      ((if a%2=0 then 1 else 0)+(if b%2=0 then 1 else 0)) * pairCount s (a/2) (b/2) := by
  exact count_odd_sum s a b

private theorem pair_even (s a b : Nat) :
    pairCount (2*s) a b =
      pairCount s (a/2) (b/2) +
      (if a%2=0 ∧ b%2=0 then priorCount s (a/2) (b/2) else 0) := by
  cases s with
  | zero => simp [priorCount, pair_zero]
  | succ s => simpa [priorCount, pairCount] using count_even_sum s a b

private theorem prior_even (s a b : Nat) :
    priorCount (2*s) a b =
      ((if a%2=0 then 1 else 0)+(if b%2=0 then 1 else 0)) * priorCount s (a/2) (b/2) := by
  cases s with
  | zero => simp [priorCount]
  | succ s =>
    simp only [priorCount, show 2*(s+1) ≠ 0 by omega, if_false, Nat.succ_ne_zero, Nat.add_sub_cancel]
    rw [show 2*(s+1)-1=2*s+1 by omega, pair_odd]

private theorem prior_odd (s a b : Nat) :
    priorCount (2*s+1) a b = pairCount (2*s) a b := by simp [priorCount]

private theorem prev_even (k a : Nat) :
    previousMask (k+1) (2*a) = 2*previousMask k a+1 := by
  cases a with
  | zero =>
    have := Nat.two_pow_pos k
    simp [previousMask, pow_succ]
    omega
  | succ a => simp [previousMask]; omega

private theorem prev_odd (k a : Nat) : previousMask (k+1) (2*a+1) = 2*a := by
  simp [previousMask]

/-- If two adjacent diagonals together have at most one allowed pair, the
    preceding left mask has exactly that many pairs on the later diagonal. -/
theorem previous_mask_small (k s a b : Nat) (hs : s < 2^k)
    (small : pairCount s a b + priorCount s a b ≤ 1) :
    pairCount s (previousMask k a) b = pairCount s a b + priorCount s a b := by
  induction k generalizing s a b with
  | zero =>
    have h : s=0 := by simpa using hs
    subst s
    simp [pair_zero, priorCount]
  | succ k ih =>
    have half : s/2 < 2^k := by rw [pow_succ] at hs; omega
    obtain ⟨u, hu | hu⟩ : ∃ u, s=2*u ∨ s=2*u+1 := ⟨s/2,by omega⟩
    all_goals obtain ⟨v,hv | hv⟩ : ∃ v, a=2*v ∨ a=2*v+1 := ⟨a/2,by omega⟩
    all_goals obtain ⟨w,hw | hw⟩ : ∃ w, b=2*w ∨ b=2*w+1 := ⟨b/2,by omega⟩
    all_goals subst s; subst a; subst b
    all_goals have hu : u < 2^k := by omega
    all_goals simp only [pair_even, pair_odd, prior_odd, prior_even, prev_even, prev_odd,
      show ∀ x : Nat, (2*x)/2=x by intro x; omega,
      show ∀ x : Nat, (2*x+1)/2=x by intro x; omega,
      show ∀ x : Nat, (2*x)%2=0 by intro x; omega,
      show ∀ x : Nat, (2*x+1)%2=1 by intro x; omega,
      Nat.one_ne_zero, and_true, true_and, and_false, false_and, if_true, if_false,
      Nat.add_zero, Nat.zero_add, Nat.one_mul, Nat.zero_mul] at small ⊢
    all_goals try rw [ih u v w hu (by omega)]
    all_goals omega

#print axioms previous_mask_small

private theorem pair_full_mask (k s b : Nat) (hs : s < 2^k) :
    pairCount s (2^k-1) b = (if s &&& b=0 then 1 else 0) := by
  unfold pairCount
  rw [show s+1=1+s by omega, prefix_split]
  have hz : prefixCount (fun i => hit s (2^k-1) b (1+i)) s = 0 := by
    apply prefix_zero
    intro i hi
    have hx : (1+i) &&& (2^k-1) = 1+i :=
      Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
    simp [hit,hx]
  rw [hz]
  simp [hit,prefixCount]

private theorem left_neighbor (k s a b : Nat) (hs : s < 2^k)
    (small : pairCount s a b + priorCount s a b ≤ 1)
    (mixed : ∀ i, a=i+1 → threeRunTest (2*s) (2*i+2) (2*b+1) =
      (middleCutCount (2*s) (2*i+1) (2*b) == 1)) :
    threeRunTest (2*s) (2*a) (2*b+1) =
      (pairCount s a b + priorCount s a b == 1) := by
  have target := previous_mask_small k s a b hs small
  cases a with
  | zero =>
    rw [show 2*0=0 by omega, threeRunTest]
    simp only [previousMask, if_true] at target
    rw [pair_full_mask k s b hs] at target
    have hz : (2*s+1) &&& (2*b)=0 ↔ s &&& b=0 := by
      have hd := Nat.and_div_two (a:=2*s+1) (b:=2*b)
      have hm := Nat.and_mod_two_eq_one (a:=2*s+1) (b:=2*b)
      rw [show (2*s+1)/2=s by omega, show (2*b)/2=b by omega] at hd
      omega
    rw [← target]
    by_cases h : s &&& b=0 <;> simp [hz,h]
  | succ a =>
    have h := mixed a rfl
    rw [show 2*(a+1)=2*a+2 by omega, h]
    change (pairCount (2*s) (2*a+1) (2*b) == 1) = _
    rw [pair_even]
    simp only [show (2*a+1)/2=a by omega, show (2*b)/2=b by omega,
      show (2*a+1)%2=1 by omega, Nat.one_ne_zero, false_and, if_false, Nat.add_zero]
    simpa [previousMask] using congrArg (fun x : Nat => x == 1) target

/-- All positive odd outside lengths are rejected for every positive even
    middle length. -/
theorem odd_odd_rejected (s a b : Nat) :
    threeRunTest (2*s) (2*a+1) (2*b+1) = false := by
  generalize h : 2*a+2*b=n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    have below (i j : Nat) (hij : i+j < n) (hi : i%2=0) (hj : j%2=0) :
        threeRunTest (2*s) (i+1) (j+1) = false := by
      have e₁ : i=2*(i/2) := by omega
      have e₂ : j=2*(j/2) := by omega
      have hh := ih (2*(i/2)+2*(j/2)) (by omega) (i/2) (j/2) rfl
      rwa [← e₁, ← e₂] at hh
    have mixed (i j : Nat) (hij : i+j < n) (hne : i%2 ≠ j%2) :
        threeRunTest (2*s) (i+1) (j+1) = (middleCutCount (2*s) i j == 1) := by
      have hb : (i%2 != j%2) = true := by simp [bne_iff_ne, hne]
      simpa only [hb, Bool.true_and] using even_parity_of_odd_odd_below (2*s) (by omega) n below i j hij
    have count : middleCutCount (2*s) (2*a) (2*b) =
        pairCount s a b + priorCount s a b := by
      change pairCount (2*s) (2*a) (2*b) = _
      rw [pair_even]
      simp [show (2*a)/2=a by omega, show (2*b)/2=b by omega,
        show (2*a)%2=0 by omega, show (2*b)%2=0 by omega]
    rw [threeRunTest]
    change (((if threeRunTest (2*s) (2*a) (2*b+1) then 1 else 0) +
      middleCutCount (2*s) (2*a) (2*b) +
      (if threeRunTest (2*s) (2*a+1) (2*b) then 1 else 0)) == 1) = false
    rw [count]
    by_cases small : pairCount s a b + priorCount s a b ≤ 1
    · have hs : s < 2^(s+1) := lt_of_lt_of_le (show s < 2^s from Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show s ≤ s+1 by omega))
      have ml (i : Nat) (ha : a=i+1) :
          threeRunTest (2*s) (2*i+2) (2*b+1) = (middleCutCount (2*s) (2*i+1) (2*b) == 1) := by
        exact mixed (2*i+1) (2*b) (by omega) (by omega)
      have mr (i : Nat) (hb : b=i+1) :
          threeRunTest (2*s) (2*i+2) (2*a+1) = (middleCutCount (2*s) (2*i+1) (2*a) == 1) := by
        exact mixed (2*i+1) (2*a) (by omega) (by omega)
      have swap₁ : pairCount s b a = pairCount s a b := middle_count_symm s b a
      have swap₂ : priorCount s b a = priorCount s a b := by
        unfold priorCount pairCount
        rw [middle_count_symm (s-1) b a]
      rw [left_neighbor (s+1) s a b hs small ml, threeRunTest_symm (2*s) (2*a+1) (2*b),
        left_neighbor (s+1) s b a hs (by simpa [swap₁,swap₂] using small) mr, swap₁, swap₂]
      by_cases hh : pairCount s a b + priorCount s a b=1 <;> simp [hh]
    · split <;> split <;> simp only [beq_eq_false_iff_ne] <;> omega

theorem even_middle_period (s k : Nat) (ht : 2*s+1 < 2^k) :
    ∀ a b, threeRunTest (2*s) a b = residueTable (2*s) k a b := by
  apply even_period_of_odd_odd (2*s) k ht (by omega)
  intro a b ha hb
  have ha' : a=2*(a/2) := by omega
  have hb' : b=2*(b/2) := by omega
  exact ha'.symm ▸ hb'.symm ▸ odd_odd_rejected s (a/2) (b/2)

#print axioms odd_odd_rejected
#print axioms even_middle_period

/-- For an even middle length m, reducing each external length modulo any
    power of two at least m preserves membership. -/
theorem even_middle_ulam_mod (m k a b : Nat) (hm : 2 ≤ m) (he : m%2=0) (hp : m ≤ 2^k) :
    isUlam (threeBlock a m b) = isUlam (threeBlock (a%2^k) m (b%2^k)) := by
  let s := (m-2)/2
  have e : m=2*s+2 := by dsimp [s]; omega
  rw [e, ← threeRunTest_correct, ← threeRunTest_correct]
  exact even_middle_period s k (by omega) a b

#print axioms even_middle_ulam_mod
end Abuku
