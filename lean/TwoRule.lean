import ThreeBridge
namespace Abuku
open PowerCuts

private theorem dis_digit (u v r s : Nat) (hr : r < 2) (hs : s < 2) :
    (2*u+r) &&& (2*v+s) = 0 ↔ u &&& v = 0 ∧ (r=0 ∨ s=0) := by
  have h := Nat.and_div_two (a:=2*u+r) (b:=2*v+s)
  have j := Nat.and_mod_two_eq_one (a:=2*u+r) (b:=2*v+s)
  have a : (2*u+r)/2=u := by omega
  have b : (2*v+s)/2=v := by omega
  rw [a,b] at h
  have c : (2*u+r)%2=r := by omega
  have d : (2*v+s)%2=s := by omega
  rw [c,d] at j
  omega

theorem pascal_dis (a b : Nat) :
    ((if a &&& (b+1) = 0 then 1 else 0) + (if (a+1) &&& b = 0 then 1 else 0) = 1) ↔
      (a+1) &&& (b+1) = 0 := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    obtain ⟨u,hu | hu⟩ : ∃ u, a=2*u ∨ a=2*u+1 := ⟨a/2,by omega⟩
    all_goals obtain ⟨v,hv | hv⟩ : ∃ v, b=2*v ∨ b=2*v+1 := ⟨b/2,by omega⟩
    all_goals subst a; subst b
    all_goals try simp only [show ∀ x : Nat, 2*x+1+1=2*(x+1)+0 by intro x; omega]
    all_goals simp only [dis_digit _ _ 0 0 (by decide) (by decide), dis_digit _ _ 0 1 (by decide) (by decide), dis_digit _ _ 1 0 (by decide) (by decide), dis_digit _ _ 1 1 (by decide) (by decide)]
    all_goals try simp
    all_goals first | exact ih u (by omega) v | simpa using dis_digit _ _ 0 0 (by decide) (by decide) | split <;> simp_all
    all_goals have h01 := dis_digit u v 0 1 (by decide) (by decide)
    all_goals have h10 := dis_digit u v 1 0 (by decide) (by decide)
    all_goals simp_all

private def runs (c : Bool) (u v : Nat) : Word :=
  List.replicate u c ++ List.replicate v (!c)

private theorem two_step (c : Bool) (a b : Nat) (hs : 0 < a+b) :
    isUlam (runs c (a+1) (b+1)) = true ↔
      (if isUlam (runs c a (b+1)) then 1 else 0) +
      (if isUlam (runs c (a+1) b) then 1 else 0) = 1 := by
  let w := runs c (a+1) (b+1)
  let C := fun t : Nat => if t ∈ cutsUsing isUlam w then 1 else 0
  have hw : w.length = a+b+2 := by simp [w,runs]; omega
  have lim : 2 ≤ w.length := by omega
  rw [isUlam_iff_one_cut w lim, cut_length_prefix]
  change prefixCount C (w.length-1) = 1 ↔ _
  have hfront : w = c :: runs c a (b+1) := by simp [w,runs,List.replicate_succ]
  have hback : w = runs c (a+1) b ++ [!c] := by simp [w,runs,List.replicate_succ',List.append_assoc]
  have hflen : (runs c a (b+1)).length = a+b+1 := by simp [runs]; omega
  have hblen : (runs c (a+1) b).length = a+b+1 := by simp [runs]; omega
  have hfne : [c] ≠ runs c a (b+1) := by intro e; have := congrArg List.length e; simp [hflen] at this; omega
  have hbne : runs c (a+1) b ≠ [!c] := by intro e; have := congrArg List.length e; simp [hblen] at this; omega
  have first : 0 ∈ cutsUsing isUlam w ↔ isUlam (runs c a (b+1)) = true := by
    simp [cutsUsing,hfront,hfne,hflen,show isUlam [c] = true by rfl]
  have last : a+b ∈ cutsUsing isUlam w ↔ isUlam (runs c (a+1) b) = true := by
    unfold cutsUsing
    simp only [List.mem_filter, List.mem_range, hw, show a+b<a+b+2-1 by omega, true_and]
    rw [hback, ← hblen]
    simp [hbne, show isUlam [!c] = true by rfl]
  have gap : prefixCount (fun i => C (1+i)) (a+b-1) = 0 := by
    apply prefix_zero
    intro i hi
    have hn : 1+i ∉ cutsUsing isUlam w := by
      intro h
      obtain ⟨_, h⟩ := List.mem_filter.mp h
      simp only [Bool.and_eq_true] at h
      by_cases hp : 1+i+1 ≤ a+1
      · have hl : w.take (1+i+1) = List.replicate (1+i+1) c := by
          simp [w,runs,List.take_append_eq_append_take,List.take_replicate,Nat.min_eq_left hp,Nat.sub_eq_zero_of_le hp]
        rw [hl] at h
        have := (isUlam_run _ _).mp h.1.2
        omega
      · have hr : w.drop (1+i+1) = List.replicate (b+1-(1+i+1-(a+1))) (!c) := by
          simp [w,runs,List.drop_append_eq_append_drop,List.drop_replicate,Nat.sub_eq_zero_of_le (show a+1≤1+i+1 by omega)]
        rw [hr] at h
        have := (isUlam_run _ _).mp h.2
        omega
    simp [C,hn]
  rw [show w.length-1=(1+(a+b-1))+1 by omega,prefixCount,prefix_split C 1 (a+b-1),gap,Nat.add_zero,
    show 1+(a+b-1)=a+b by omega]
  simp [prefixCount,C,first,last]

theorem twoBlock_verified : TwoBlockRule := by
  intro c a b
  change isUlam (runs c (a+1) (b+1)) = true ↔ a &&& b = 0
  generalize hs : a+b=s
  induction s using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    cases a with
    | zero =>
      cases b with
      | zero => cases c <;> decide
      | succ b =>
        rw [two_step c 0 (b+1) (by omega)]
        have h₁ : isUlam (runs c 0 (b+1+1)) ≠ true := by
          simp [runs,isUlam_run]
        have h₂ := (ih b (by omega) 0 b (by omega)).mpr (by simp)
        simp [h₁,h₂]
    | succ a =>
      cases b with
      | zero =>
        rw [two_step c (a+1) 0 (by omega)]
        have h₁ := (ih a (by omega) a 0 (by omega)).mpr (by simp)
        have h₂ : isUlam (runs c (a+1+1) 0) ≠ true := by
          simp [runs,isUlam_run]
        simp [h₁,h₂]
      | succ b =>
        rw [two_step c (a+1) (b+1) (by omega)]
        have h₁ := ih (a+(b+1)) (by omega) a (b+1) rfl
        have h₂ := ih ((a+1)+b) (by omega) (a+1) b rfl
        simp only [h₁,h₂]
        exact pascal_dis a b

/-- Conjecture 4 in the positive integer parameters of the paper. -/
theorem conjecture_four (a b k : Nat) (ha : 0<a) (hb : 0<b) (hk : 0<k) :
    isUlam (threeBlock a (2^k) b) = true ↔ (a+b) % (2^k) = 1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  apply (edge_count twoBlock_verified n a b).trans
  let M := 2^(n+1)
  have hm : 1<M := by dsimp [M]; rw [pow_succ]; have := Nat.two_pow_pos n; omega
  change (a+b+1)%M=0 ↔ _ % M=1
  rw [show a+1+(b+1)=a+b+1+1 by omega, Nat.add_mod (a+b+1) 1 M]
  have hlt := Nat.mod_lt (a+b+1) (by omega : 0<M)
  rw [Nat.mod_eq_of_lt hm]
  by_cases h : (a+b+1)%M+1 < M
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show (a+b+1)%M+1=M by omega, Nat.mod_self]; omega

#print axioms twoBlock_verified
#print axioms conjecture_four
/-- The published statement uses the length of the entire word. -/
theorem conjecture_four_length (a b k : Nat) (ha : 0<a) (hb : 0<b) (hk : 0<k) :
    let w := threeBlock a (2^k) b
    isUlam w = true ↔ w.length % (2^k) = 1 := by
  dsimp only
  rw [conjecture_four a b k ha hb hk]
  have hl : (threeBlock a (2^k) b).length = (a+b)+2^k := by simp [threeBlock]; omega
  rw [hl, Nat.add_mod_right]
#print axioms conjecture_four_length
end Abuku
