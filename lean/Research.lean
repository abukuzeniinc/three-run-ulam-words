import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas

namespace Abuku
open scoped BigOperators

/-- Erdős 287, stated as a proposition with no proof assumed. -/
def GapConjecture : Prop :=
  ∀ (k : ℕ) (s : Fin k → ℕ), 2 ≤ k → StrictMono s →
    (∀ i, 1 < s i) → (∑ i, (1 : ℚ) / s i) = 1 →
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j

private theorem sum_den_free {p : ℕ} (hp : p.Prime) (D : Finset ℕ)
    (h : ∀ d ∈ D, ¬ p ∣ d) : ¬ p ∣ (∑ d ∈ D, (d : ℚ)⁻¹).den := by
  induction D using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert a D ha ih =>
    rw [Finset.sum_insert ha]
    intro hdiv
    rcases hp.dvd_mul.mp (dvd_trans hdiv (Rat.add_den_dvd _ _)) with h₁ | h₂
    · have hn := h a (Finset.mem_insert_self a D)
      rw [Rat.inv_natCast_den] at h₁
      split at h₁
      · exact hp.not_dvd_one h₁
      · exact hn h₁
    · exact ih (fun d hd => h d (Finset.mem_insert_of_mem hd)) h₂

/-- A prime above half of a denominator bound is excluded. -/
theorem large_prime_absent (D : Finset ℕ) {b p : ℕ} (hp : p.Prime)
    (hpos : ∀ d ∈ D, 0 < d) (hb : ∀ d ∈ D, d ≤ b) (hlt : b < 2*p)
    (hs : (∑ d ∈ D, (d : ℚ)⁻¹) = 1) : p ∉ D := by
  intro hmem
  let S := D.erase p
  have hfree : ∀ d ∈ S, ¬ p ∣ d := by
    intro d hd hpd
    obtain ⟨hne, hin⟩ := Finset.mem_erase.mp hd
    have hle := hb d hin
    have hdpos := hpos d hin
    obtain ⟨m, hm⟩ := hpd
    have hm2 : 2 ≤ m := by
      cases m with
      | zero => simp_all
      | succ m => cases m with
                  | zero => simp_all
                  | succ m => omega
    have := Nat.mul_le_mul_left p hm2
    omega
  let q : ℚ := ∑ d ∈ S, (d : ℚ)⁻¹
  have he : (p : ℚ)⁻¹ + q = 1 := (Finset.add_sum_erase D _ hmem).trans hs
  have he' : (p : ℚ)⁻¹ = 1 + -q := by
    rw [← he, add_assoc, add_neg_cancel, add_zero]
  have hd := Rat.add_den_dvd (1 : ℚ) (-q)
  rw [← he', Rat.inv_natCast_den_of_pos hp.pos] at hd
  exact sum_den_free hp S hfree (by simpa [q] using hd)

#print axioms large_prime_absent

/- Exact finite part of the one-hole argument, including both endpoints. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem one_hole_small : ∀ a h b : Fin 11, 2 ≤ a.val → a < h → h < b →
    (∑ d ∈ (Finset.range (b.val+1)).filter (fun d => a.val ≤ d ∧ d ≠ h.val),
      (2520 : ℕ) / d) ≠ 2520 := by decide

#print axioms one_hole_small

abbrev Word := List Bool

/-- A finite recursion by length budget. Proper cuts use two nonempty words. -/
def wordTest : Nat → Word → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | _ + 1, [_] => true
  | fuel + 1, a :: b :: rest =>
    let w := a :: b :: rest
    ((List.range (w.length - 1)).filter fun t =>
      let l := w.take (t+1)
      let r := w.drop (t+1)
      l != r && wordTest fuel l && wordTest fuel r).length == 1

def isUlam (w : Word) := wordTest w.length w

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def value (w : Word) : Nat :=
  w.foldl (fun x bit => 2*x + (if bit then 1 else 0)) 0

/-- Conjecture 3, using the epsilon definition of convergence and rational radii. -/
def ResidueConjecture : Prop :=
  ∀ N : ℕ, 1 < N → ∀ a : Fin N, ∀ ε : ℚ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K,
    let U := (words n).filter isUlam
    let hits := U.filter (fun w => value w % N == a.val)
    |(hits.length : ℚ) / U.length - 1 / (N : ℚ)| < ε

theorem examples :
    isUlam [false,true] = true ∧ isUlam [false,true,false] = false := by decide

#print axioms examples
end Abuku
