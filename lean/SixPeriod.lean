import ArbitraryMiddle

namespace Abuku
open PowerCuts

private def sixTile (a b : Nat) : Bool := (([10, 1, 128, 65, 160, 80, 40, 20] : List Nat)[a%8]!).testBit (b%8)

private theorem hit_mod8 {i : Nat} (a b : Nat) (hi : i < 5) :
    hit 4 a b i = hit 4 (a%8) (b%8) i := by
  have mask (x y : Nat) (hx : x<8) : x &&& y = x &&& (y%8) := by
    have ha : x &&& 7=x := by simpa using Nat.and_two_pow_sub_one_of_lt_two_pow (n:=3) hx
    have hb : y &&& 7=y%8 := by simpa using Nat.and_two_pow_sub_one_eq_mod y 3
    rw [← hb, ← Nat.and_assoc, Nat.and_comm x y, Nat.and_assoc, ha, Nat.and_comm]
  unfold hit
  rw [mask i a (by omega), mask (4-i) b (by omega)]

private theorem sixCertificate (a b : Fin 8) :
    sixTile (a.val+1) (b.val+1) =
      (((if sixTile a.val (b.val+1) then 1 else 0) +
        prefixCount (hit 4 a.val b.val) 5 +
        (if sixTile (a.val+1) b.val then 1 else 0)) == 1) := by
  decide +revert

theorem six_tile_correct (a b : Nat) : threeRunTest 4 a b = sixTile a b := by
  cases a with
  | zero =>
    cases b with
    | zero => simp [threeRunTest, sixTile]
    | succ b =>
      have h : (b+1)%8 = (b%8+1)%8 := (Nat.mod_add_mod _ _ _).symm
      have r : ∀ j : Fin 8, (5 &&& j.val == 0) = sixTile 0 (j.val+1) := by decide
      have hh := r ⟨b%8, Nat.mod_lt _ (by decide)⟩
      have mask : 5 &&& b = 5 &&& (b%8) := by
        rw [← show b &&& 7 = b%8 by simpa using Nat.and_two_pow_sub_one_eq_mod b 3,
          ← Nat.and_assoc, Nat.and_comm 5 b, Nat.and_assoc]
        rfl
      rw [threeRunTest, mask, hh]
      simp only [sixTile, Nat.mod_mod, ← h]
  | succ a =>
    cases b with
    | zero =>
      have h : (a+1)%8 = (a%8+1)%8 := (Nat.mod_add_mod _ _ _).symm
      have r : ∀ j : Fin 8, (j.val &&& 5 == 0) = sixTile (j.val+1) 0 := by decide
      have hh := r ⟨a%8, Nat.mod_lt _ (by decide)⟩
      have mask : a &&& 5 = (a%8) &&& 5 := by
        rw [← show a &&& 7 = a%8 by simpa using Nat.and_two_pow_sub_one_eq_mod a 3, Nat.and_assoc]
        rfl
      rw [threeRunTest, mask, hh]
      simp only [sixTile, Nat.mod_mod, ← h]
    | succ b =>
      rw [threeRunTest, six_tile_correct a (b+1), six_tile_correct (a+1) b]
      have ha : (a+1)%8 = (a%8+1)%8 := (Nat.mod_add_mod _ _ _).symm
      have hb : (b+1)%8 = (b%8+1)%8 := (Nat.mod_add_mod _ _ _).symm
      have hc : prefixCount (hit 4 a b) 5 = prefixCount (hit 4 (a%8) (b%8)) 5 :=
        prefix_congr (fun i hi => hit_mod8 a b hi)
      have h := sixCertificate ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨b%8, Nat.mod_lt _ (by decide)⟩
      simpa only [sixTile, Nat.mod_mod, ← ha, ← hb, ← hc] using h.symm
termination_by a+b

theorem middle_six_periodic (a b : Nat) :
    isUlam (threeBlock a 6 b) = isUlam (threeBlock (a%8) 6 (b%8)) := by
  rw [← threeRunTest_correct 4 a b, ← threeRunTest_correct 4 (a%8) (b%8),
    six_tile_correct a b, six_tile_correct (a%8) (b%8)]
  simp only [sixTile, Nat.mod_mod]

#print axioms middle_six_periodic
end Abuku
