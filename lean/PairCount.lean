import MaskPeriod

namespace Abuku.PowerCuts

/-- Indicator for the pair (x,t-x) on the antidiagonal of sum t. -/
def hit (t a b x : Nat) : Nat :=
  if x ≤ t ∧ x &&& a = 0 ∧ (t-x) &&& b = 0 then 1 else 0

def prefixCount (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixCount f n + f n

private theorem split_prefix (f g h : Nat → Nat) (c d m : Nat)
    (he : ∀ x < m, f (2*x) = c * g x) (ho : ∀ x < m, f (2*x+1) = d * h x) :
    prefixCount f (2*m) = c * prefixCount g m + d * prefixCount h m := by
  induction m with
  | zero => simp [prefixCount]
  | succ m ih =>
    rw [Nat.mul_succ, show 2*m+2 = (2*m+1)+1 by omega]
    simp only [prefixCount, Nat.mul_add]
    rw [ih (fun x hx => he x (by omega)) (fun x hx => ho x (by omega)),
      he m (by omega), ho m (by omega)]
    omega

private theorem mask_step (x a : Nat) : x &&& a = 0 ↔
    (x/2 &&& (a/2)) = 0 ∧ (x%2 = 0 ∨ a%2 = 0) := by
  have hh := Nat.and_div_two (a:=x) (b:=a)
  have hl := Nat.and_mod_two_eq_one (a:=x) (b:=a)
  omega

private theorem hit_digit (t a b x u v : Nat) (hu : u < 2) (hv : v < 2) :
    hit (2*t+u+v) a b (2*x+u) =
    (if (u=0 ∨ a%2=0) ∧ (v=0 ∨ b%2=0) then 1 else 0) * hit t (a/2) (b/2) x := by
  by_cases hx : x ≤ t
  · have hle : 2*x+u ≤ 2*t+u+v := by omega
    have hd : 2*t+u+v-(2*x+u) = 2*(t-x)+v := by omega
    have h₁ : (2*x+u)/2 = x := by omega
    have h₂ : (2*x+u)%2 = u := by omega
    have h₃ : (2*(t-x)+v)/2 = t-x := by omega
    have h₄ : (2*(t-x)+v)%2 = v := by omega
    simp only [hit, hle, hx, true_and, hd, mask_step (2*x+u) a,
      mask_step (2*(t-x)+v) b, h₁,h₂,h₃,h₄]
    split_ifs <;> simp_all
  · have hbad : ¬ 2*x+u ≤ 2*t+u+v := by omega
    simp [hit,hx,hbad]

/-- Split all x+y=2s+2 by the shared parity of x and y. -/
theorem count_even_sum (s a b : Nat) :
    prefixCount (hit (2*(s+1)) a b) (2*(s+1)+1) =
      prefixCount (hit (s+1) (a/2) (b/2)) (s+2) +
      (if a%2=0 ∧ b%2=0 then prefixCount (hit s (a/2) (b/2)) (s+1) else 0) := by
  rw [prefixCount]
  rw [split_prefix _ (hit (s+1) (a/2) (b/2)) (hit s (a/2) (b/2))
      1 (if a%2=0 ∧ b%2=0 then 1 else 0) (s+1)]
  · have endHit := hit_digit (s+1) a b (s+1) 0 0 (by decide) (by decide)
    simp only [Nat.add_zero, or_true, true_or, and_self, if_true, one_mul] at endHit
    rw [endHit]
    simp only [one_mul, show s+2=(s+1)+1 by omega, prefixCount]
    split <;> simp_all <;> omega
  · intro x _
    simpa using hit_digit (s+1) a b x 0 0 (by decide) (by decide)
  · intro x _
    have eq : 2*(s+1)=2*s+1+1 := by omega
    simpa [← eq] using hit_digit s a b x 1 1 (by decide) (by decide)

/-- Split all x+y=2s+1 by which side contributes the odd digit. -/
theorem count_odd_sum (s a b : Nat) :
    prefixCount (hit (2*s+1) a b) (2*s+2) =
      ((if a%2=0 then 1 else 0) + (if b%2=0 then 1 else 0)) *
        prefixCount (hit s (a/2) (b/2)) (s+1) := by
  rw [show 2*s+2=2*(s+1) by omega]
  rw [split_prefix _ (hit s (a/2) (b/2)) (hit s (a/2) (b/2))
      (if b%2=0 then 1 else 0) (if a%2=0 then 1 else 0) (s+1)]
  · rw [← Nat.add_mul, Nat.add_comm (if b%2=0 then 1 else 0)]
  · intro x _
    simpa using hit_digit s a b x 0 1 (by decide) (by decide)
  · intro x _
    simpa using hit_digit s a b x 1 0 (by decide) (by decide)

#print axioms count_even_sum
#print axioms count_odd_sum

theorem complementary_counts (k a b : Nat) :
    prefixCount (hit (2^k-1) a b) (2^k) = complementary k a b := by
  induction k generalizing a b with
  | zero => simp [prefixCount,hit,complementary]
  | succ k ih =>
    let m := 2^k
    have hm : 0 < m := Nat.two_pow_pos _
    rw [pow_succ, Nat.mul_comm (2^k) 2]
    change prefixCount (hit (2*m-1) a b) (2*m) = _
    have ht : 2*m-1 = 2*(m-1)+0+1 := by omega
    have ht' : 2*m-1 = 2*(m-1)+1+0 := by omega
    rw [split_prefix _ (hit (m-1) (a/2) (b/2)) (hit (m-1) (a/2) (b/2))
      (if b%2=0 then 1 else 0) (if a%2=0 then 1 else 0) m]
    · rw [← Nat.add_mul, ih]; simp only [complementary]
      congr 1
      split <;> split <;> omega
    · intro x _; simpa [ht] using hit_digit (m-1) a b x 0 1 (by decide) (by decide)
    · intro x _; simpa [ht'] using hit_digit (m-1) a b x 1 0 (by decide) (by decide)

theorem internal_counts (n a b : Nat) :
    prefixCount (hit (2^(n+1)-2) a b) (2^(n+1)) = internal n a b := by
  induction n generalizing a b with
  | zero => simp [prefixCount, hit, internal]
  | succ n ih =>
    let m := 2^(n+1)
    have hm : 2 ≤ m := by
      have := Nat.two_pow_pos n
      dsimp [m]; rw [pow_succ]; omega
    rw [pow_succ (2:Nat) (n+1), Nat.mul_comm (2^(n+1)) 2]
    change prefixCount (hit (2*m-2) a b) (2*m) = _
    have ht : 2*m-2 = 2*(m-1)+0+0 := by omega
    have ht' : 2*m-2 = 2*(m-2)+1+1 := by omega
    rw [split_prefix _ (hit (m-1) (a/2) (b/2)) (hit (m-2) (a/2) (b/2))
      1 (if a%2=0 ∧ b%2=0 then 1 else 0) m]
    · rw [one_mul, complementary_counts, ih]
      simp only [internal]
      split <;> simp_all
    · intro x _; simpa [ht] using hit_digit (m-1) a b x 0 0 (by decide) (by decide)
    · intro x _; simpa [ht'] using hit_digit (m-2) a b x 1 1 (by decide) (by decide)

theorem counted_unique (n a b : Nat) :
    let m := 2^(n+1)
    prefixCount (hit (m-2) a b) m + (if (a+b)%m=0 then 2 else 0) = 1 ↔
      (a+b+1)%m = 0 := by
  dsimp only
  rw [internal_counts]
  exact unique_cut_mod n a b

#print axioms internal_counts
#print axioms counted_unique
end Abuku.PowerCuts
