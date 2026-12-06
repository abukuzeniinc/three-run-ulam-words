import PowerCuts

namespace Abuku.PowerCuts

/-- The mask may be reduced before running the complementary-bit recursion. -/
theorem complementary_mod (k a b : Nat) :
    complementary k (a % 2^k) (b % 2^k) = complementary k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [complementary, pow_succ, Nat.mod_mul_left_div_self,
      Nat.mod_mul_left_mod, ih]

/-- The internal count is periodic even when the raw masks exceed the width. -/
theorem internal_mod (n a b : Nat) :
    internal n (a % 2^(n+1)) (b % 2^(n+1)) = internal n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ (2:Nat) (n+1)]
    simp only [internal, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod,
      complementary_mod, ih]

private theorem rem_zero_below_twice {m t : Nat} (h : t < 2*m) :
    t % m = 0 ↔ t = 0 ∨ t = m := by
  by_cases ht : t < m
  · rw [Nat.mod_eq_of_lt ht]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show t-m < m by omega)]
    omega

/-- Direct congruence criterion for unrestricted masks a,b. The outside
cuts contribute two exactly when their sum vanishes modulo the width. -/
theorem unique_cut_mod (n a b : Nat) :
    let m := 2^(n+1)
    internal n a b + (if (a+b)%m = 0 then 2 else 0) = 1 ↔
      (a+b+1)%m = 0 := by
  let m := 2^(n+1)
  change internal n a b + (if (a+b)%m = 0 then 2 else 0) = 1 ↔ (a+b+1)%m = 0
  have hm : 0 < m := Nat.two_pow_pos _
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  have h₀ : (a+b)%m = 0 ↔ a%m+b%m = 0 ∨ a%m+b%m = m := by
    rw [Nat.add_mod]; exact rem_zero_below_twice (by omega)
  have h₁ : (a+b+1)%m = (a%m+b%m+1)%m := by
    calc
      _ = ((a+b)%m+1)%m := (Nat.mod_add_mod _ _ _).symm
      _ = _ := by rw [Nat.add_mod a b, Nat.mod_add_mod]
  rw [h₁, rem_zero_below_twice (show a%m+b%m+1 < 2*m by omega),
    ← internal_mod n a b]
  simp only [h₀, Nat.add_one_ne_zero, false_or]
  simpa [m] using unique_cut n (a%m) (b%m) ha hb

#print axioms unique_cut_mod
end Abuku.PowerCuts
