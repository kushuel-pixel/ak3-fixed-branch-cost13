import AK3FactorBridgeEquations

namespace AK3.FactorBridge
open AK3.FactorWitness
open AK3.LabelReplay.Grounding
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

abbrev Term := Nat × Nat × Nat

def pre (r : Route) := r.right.take r.cross
def post (r : Route) := r.right.drop (r.cross+1)
def mid (r : Route) : Term := r.right[r.cross]?.getD (0,0,0)

def knownTerms (i : Nat) (xs : List Term) : Bool :=
  xs.all fun (_,k,j) => k == 0 || (k == 1 && decide (j < i) && ((route j).cross == 8))

def shape (i : Nat) : Bool :=
  let r := route i
  match r.left with
  | (g,k,_)::xs =>
    (g == 0) && (k == 2) && knownTerms i xs &&
    (if r.cross == 8 then knownTerms i r.right else
      decide (r.cross < r.right.length) && ((mid r).2.1 == 3) &&
      knownTerms i (pre r) && knownTerms i (post r))
  | [] => false

def knownProd (h : B) (v : Nat → Perm5) (ts : List Term) :=
  termProd h v 1 1 ts

theorem termProd_append (h : B) (v : Nat → Perm5) (x y : Perm5) (xs ys : List Term) :
    termProd h v x y (xs ++ ys) = termProd h v x y xs * termProd h v x y ys := by
  induction xs with
  | nil => simp [termProd]
  | cons p xs ih =>
    rcases p with ⟨a,b,c⟩
    simp only [List.cons_append,termProd,ih,mul_assoc]

theorem knownProd_congr (i : Nat) (ts : List Term) (ht : knownTerms i ts = true)
    (h : B) (v u : Nat → Perm5) (x y : Perm5)
    (hv : ∀ j < i, (route j).cross = 8 → v j = u j) :
    termProd h v x y ts = knownProd h u ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    rcases a with ⟨g,k,j⟩
    simp only [knownTerms,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      decide_eq_true_eq] at ht
    have aa := ih ht.2
    change (_ * termProd h v x y ts) = (_ * (termProd h u 1 1 ts))
    rw [aa]
    rcases ht.1 with hk|⟨⟨hk,hj⟩,hc⟩
    · subst k
      rfl
    · subst k
      simp only [knownProd,atom,show ¬ (1 : Nat) = 0 by decide,ite_true,ite_false,hv j hj hc]

private theorem shape_left (i : Nat) (ok : shape i = true) :
    ∃ j : Nat, (route i).left = (0,2,j)::(route i).left.tail := by
  cases hl : (route i).left with
  | nil => simp [shape,hl] at ok
  | cons a as =>
    rcases a with ⟨g,k,j⟩
    simp only [shape,hl,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨j,by rw [ok.1.1.1,ok.1.1.2]; rfl⟩

theorem shape_data (i : Nat) (ok : shape i = true) :
    knownTerms i (route i).left.tail = true ∧
    (if (route i).cross == 8 then knownTerms i (route i).right else
      decide ((route i).cross < (route i).right.length) && ((mid (route i)).2.1 == 3) &&
      knownTerms i (pre (route i)) && knownTerms i (post (route i))) = true := by
  obtain ⟨j,hj⟩ := shape_left i ok
  unfold shape at ok
  dsimp only at ok
  rw [hj] at ok
  simp only [Bool.and_eq_true] at ok
  exact ⟨ok.1.2,ok.2⟩

theorem read_left_form (d h : B) (i : Nat) (hs : shape i = true)
    (v : Nat → Perm5) (hv : lowCorrect d i v) (y : Perm5) :
    termProd h (actualLow d) (actualLow d i) y (route i).left =
      (actualLow d i)⁻¹ * knownProd h v (route i).left.tail := by
  obtain ⟨j,hl⟩ := shape_left i hs
  have hk := (shape_data i hs).1
  have hb : ∀ j < i, (route j).cross = 8 → actualLow d j = v j := hv
  have eq := knownProd_congr i (route i).left.tail hk h (actualLow d) v (actualLow d i) y hb
  conv => lhs; rw [hl]
  simp only [termProd,eq,atom,show ¬ (2 : Nat) = 0 by decide,show ¬ (2 : Nat) = 1 by decide,
    ite_true,ite_false,show decode (code 0) = 1 from decode_one,one_mul,inv_one,mul_one]

theorem read_low_form (d h : B) (i : Nat) (hs : shape i = true)
    (hc : (route i).cross = 8) (v : Nat → Perm5) (hv : lowCorrect d i v) :
    termProd h (actualLow d) (actualLow d i) (actualLow d i) (route i).right =
      knownProd h v (route i).right := by
  have hk := (shape_data i hs).2
  simp only [hc,beq_self_eq_true,ite_true] at hk
  exact knownProd_congr i _ hk h (actualLow d) v _ _ hv

private theorem take_middle_drop {A : Type} (xs : List A) (n : Nat) (hn : n < xs.length) :
    xs = xs.take n ++ [xs[n]] ++ xs.drop (n+1) := by
  have e := List.take_append_drop n xs
  have ex : xs.drop n = xs[n] :: xs.drop (n+1) := by
    exact List.drop_eq_getElem_cons hn
  rw [ex] at e
  simpa only [List.append_assoc,List.singleton_append] using e.symm

theorem read_cycle_form (d h : B) (i : Nat) (hs : shape i = true)
    (hc : (route i).cross ≠ 8) (v : Nat → Perm5) (hv : lowCorrect d i v) (y : Perm5) :
    let r := route i
    let g := decode (code (mid r).1)
    termProd h (actualLow d) (actualLow d i) y r.right =
      knownProd h v (pre r) * (g * y⁻¹ * g⁻¹) * knownProd h v (post r) := by
  have hk := (shape_data i hs).2
  simp only [beq_false_of_ne hc,Bool.false_eq_true,ite_false,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at hk
  obtain ⟨⟨⟨hn,ht⟩,hp⟩,hq⟩ := hk
  have split : (route i).right = pre (route i) ++ [mid (route i)] ++ post (route i) := by
    unfold pre post mid
    rw [List.getElem?_eq_getElem hn]
    exact take_middle_drop (route i).right (route i).cross hn
  dsimp
  conv => lhs; rw [split]
  simp only [termProd_append]
  rw [knownProd_congr i _ hp h (actualLow d) v (actualLow d i) y hv,
      knownProd_congr i _ hq h (actualLow d) v (actualLow d i) y hv]
  -- The middle factor is the successor read, independently of its third field.
  generalize hh : mid (route i) = m at ht ⊢
  rcases m with ⟨a,b,c⟩
  change b = 3 at ht
  subst b
  simp only [termProd,atom,show ¬ (3 : Nat) = 0 by decide,
    show ¬ (3 : Nat) = 1 by decide,show ¬ (3 : Nat) = 2 by decide,ite_false,mul_one]

#print axioms read_left_form
#print axioms read_cycle_form
end
end AK3.FactorBridge
