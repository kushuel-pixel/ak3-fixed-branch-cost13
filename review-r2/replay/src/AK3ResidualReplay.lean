import AK3WordGroupSemantics

namespace AK3.LabelReplay

/-- Replays the same alignment rules, but the terminal word pair is retained. -/
def runResidual (x y : List Atom) : Script → List Atom → List Atom → Bool
  | .done, l,r => eqW l x && eqW r y
  | .skip n t,l,r =>
      eqW (l.take n) (r.take n) && runResidual x y t (l.drop n) (r.drop n)
  | .swap t,l,r => runResidual y x t r l
  | .peel t,.power w a b::l,r =>
      (0 < b) && runResidual x y t (w ++ emit w a (b-1) ++ l) r
  | .shift n v prem t,l,r =>
      match l.drop n with
      | .power w a b::rest =>
          run prem (l.take n ++ w) (v ++ l.take n) &&
          runResidual x y t (.power v a b::(l.take n ++ rest)) r
      | _ => false
  | .diff prem t,.power v a b::l,.power w c d::r =>
      (c ≤ a && d ≤ b) && run prem v w &&
      runResidual x y t (emit v (a-c) (b-d) ++ l) r
  | _,_,_ => false

def groupDiff {G : Type*} [Group G] (f : Nat → G) (u : Nat) (l r : List Atom) :=
  (denote f u l)⁻¹ * denote f u r

theorem cancel_left_pair {G : Type*} [Group G] (f : Nat → G) (u : Nat) (p l r : List Atom) :
    groupDiff f u (p++l) (p++r) = groupDiff f u l r := by
  simp only [groupDiff,denote_append]
  group

theorem groupDiff_swap {G : Type*} [Group G] (f : Nat → G) (u : Nat) (l r : List Atom) :
    groupDiff f u r l = (groupDiff f u l r)⁻¹ := by
  simp [groupDiff,mul_inv_rev]

theorem peel_groupDiff {G : Type*} [Group G] (f : Nat → G) (u a b c d : Nat)
    (v w l r : List Atom) (same : word u v = word u w) (ha : c≤a) (hb : d≤b) :
    groupDiff f u (.power v a b :: l) (.power w c d :: r) =
      groupDiff f u (emit v (a-c) (b-d) ++ l) r := by
  have H : denote f u v = denote f u w := congrArg (readGroup f) same
  have E : a*u+b = (c*u+d)+((a-c)*u+(b-d)) := by
    have P : c*u+(a-c)*u = a*u := by rw [← Nat.add_mul,Nat.add_sub_of_le ha]
    omega
  have emit_power : denote f u (emit v (a-c) (b-d)) = (denote f u v)^((a-c)*u+(b-d)) := by
    simp [denote,emit_sound,readGroup_repeat]
  simp only [groupDiff,denote_pow,denote_append,emit_power]
  rw [E,pow_add,← H]
  group

/-- The residual certificate is independent of both the exponent and the group. -/
theorem residual_sound {G : Type*} [Group G] (f : Nat → G) (u : Nat)
    (cert : Script) (l r x y : List Atom) (h : runResidual x y cert l r = true) :
    groupDiff f u l r = groupDiff f u x y := by
  induction cert generalizing l r x y with
  | done =>
      simp only [runResidual,Bool.and_eq_true] at h
      rw [eqW_sound _ _ h.1,eqW_sound _ _ h.2]
  | skip n t ih =>
      simp only [runResidual,Bool.and_eq_true] at h
      have eq := eqW_sound _ _ h.1
      calc
        groupDiff f u l r =
            groupDiff f u (l.take n ++ l.drop n) (r.take n ++ r.drop n) := by
              rw [List.take_append_drop,List.take_append_drop]
        _ = groupDiff f u (l.drop n) (r.drop n) := by rw [eq,cancel_left_pair]
        _ = _ := ih _ _ _ _ h.2
  | swap t ih =>
      have e := ih r l y x h
      rw [groupDiff_swap f u l r,groupDiff_swap f u x y] at e
      exact inv_injective e
  | peel t ih =>
      cases l with
      | nil => simp [runResidual] at h
      | cons a l =>
        cases a with
        | letter => simp [runResidual] at h
        | power w a b =>
          simp only [runResidual,Bool.and_eq_true,decide_eq_true_eq] at h
          have e := congrArg (readGroup f) (expose u w l a b h.1)
          have ep : denote f u (.power w a b :: l) = denote f u (w ++ emit w a (b-1) ++ l) := e
          calc
           groupDiff f u (.power w a b :: l) r =
               groupDiff f u (w ++ emit w a (b-1) ++ l) r := by simp only [groupDiff,ep]
           _ = _ := ih _ _ _ _ h.2
  | shift n v p t ih₁ ih₂ =>
      simp only [runResidual] at h
      cases hd : l.drop n with
      | nil => simp [hd] at h
      | cons a rest =>
        cases a with
        | letter => simp [hd] at h
        | power w a b =>
          simp only [hd,Bool.and_eq_true] at h
          have e := congrArg (readGroup f) (shift u (l.take n) w v rest a b
            (run_sound p _ _ h.1 u))
          have E : denote f u l = denote f u (.power v a b :: (l.take n ++ rest)) := by
            conv => lhs; rw [← List.take_append_drop n l,hd]
            exact e
          calc
            groupDiff f u l r = groupDiff f u (.power v a b :: (l.take n ++ rest)) r := by
              simp only [groupDiff,E]
            _ = _ := ih₂ _ _ _ _ h.2
  | diff p t ih₁ ih₂ =>
      cases l with
      | nil => simp [runResidual] at h
      | cons i l =>
        cases r with
        | nil => cases i <;> simp [runResidual] at h
        | cons j r =>
          cases i <;> cases j <;> simp only [runResidual,Bool.and_eq_true,decide_eq_true_eq] at h
          · contradiction
          · contradiction
          · contradiction
          · exact (peel_groupDiff f u _ _ _ _ _ _ _ _
                (run_sound p _ _ h.1.2 u) h.1.1.1 h.1.1.2).trans (ih₂ _ _ _ _ h.2)

#print axioms residual_sound
end AK3.LabelReplay
