import Mathlib.Data.Nat.Prime.Basic

namespace Abuku.PowerCuts

/-- Count assignments of complementary bits to x,y, subject to the two masks. -/
def complementary : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | k+1, a, b =>
    ((1 - a%2) + (1 - b%2)) * complementary k (a/2) (b/2)

theorem complementary_one (k a b : Nat) (ha : a < 2^k) (hb : b < 2^k) :
    complementary k a b = 1 ↔ a+b+1 = 2^k := by
  induction k generalizing a b with
  | zero => simp at ha hb; subst a; subst b; decide
  | succ k ih =>
    rw [pow_succ] at ha hb ⊢
    have h := ih (a/2) (b/2) (by omega) (by omega)
    have ha' : a%2 = 0 ∨ a%2 = 1 := by omega
    have hb' : b%2 = 0 ∨ b%2 = 1 := by omega
    rcases ha' with h₁|h₁ <;> rcases hb' with h₂|h₂ <;>
      simp [complementary, h₁, h₂] <;> omega

/-- At width n+1 the target x+y is 2^(n+1)-2. Even low bits
leave complementary high bits; odd low bits leave the smaller target. -/
def internal : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n+1, a, b =>
    complementary (n+1) (a/2) (b/2) +
    (if a%2 = 0 ∧ b%2 = 0 then internal n (a/2) (b/2) else 0)

theorem internal_one (n a b : Nat) (ha : a < 2^(n+1)) (hb : b < 2^(n+1)) :
    (a+b+1 = 2^(n+1) → internal n a b = 1) ∧
    (internal n a b = 1 →
      a+b+1 = 2^(n+1) ∨ a+b = 0 ∨ a+b = 2^(n+1)) := by
  induction n generalizing a b with
  | zero => simp [internal] at *; omega
  | succ n ih =>
    rw [pow_succ (2:Nat) (n+1)] at ha hb ⊢
    have ha' : a/2 < 2^(n+1) := by omega
    have hb' : b/2 < 2^(n+1) := by omega
    have hc := complementary_one (n+1) (a/2) (b/2) ha' hb'
    obtain ⟨hf,hn⟩ := ih (a/2) (b/2) ha' hb'
    by_cases he : a%2 = 0 ∧ b%2 = 0
    · rw [internal, if_pos he]
      obtain ⟨he₁,he₂⟩ := he
      constructor
      · omega
      · intro h
        by_cases hc1 : complementary (n+1) (a/2) (b/2) = 1
        · have := hf (hc.mp hc1); omega
        · have hf1 : internal n (a/2) (b/2) = 1 := by omega
          specialize hn hf1
          omega
    · rw [internal, if_neg he, Nat.add_zero]
      constructor <;> intro h
      · apply hc.mpr; omega
      · have := hc.mp h; omega

/-- Include the two possible outside cuts. Within the mask range their
congruence condition is exactly a+b = 0 or a+b = width modulus. -/
theorem unique_cut (n a b : Nat) (ha : a < 2^(n+1)) (hb : b < 2^(n+1)) :
    internal n a b + (if a+b = 0 ∨ a+b = 2^(n+1) then 2 else 0) = 1
    ↔ a+b+1 = 2^(n+1) := by
  obtain ⟨hs,hn⟩ := internal_one n a b ha hb
  have hp : 0 < 2^n := Nat.two_pow_pos n
  split <;> rename_i h
  · rw [pow_succ] at h ⊢; omega
  · omega

#print axioms unique_cut
end Abuku.PowerCuts
