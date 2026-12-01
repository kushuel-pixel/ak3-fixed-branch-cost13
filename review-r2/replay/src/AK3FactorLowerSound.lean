import AK3FactorLowerPlanSix

namespace AK3.FactorLower
open AK3.FactorWitness
set_option maxHeartbeats 4000000

def groupValue (w : List Int) (n : Nat) (state : Array Perm5) :
    Nat × Nat × Nat × Nat → Perm5
  | (k,i,j,t) =>
    let get := fun x => state[x]?.getD 1
    if k = 0 then get i * get j
    else if k = 1 then (get i)⁻¹
    else if k = 2 then
      let g := readW (groupOps Perm5) (fun z =>
        if z.val = 0 then decode (code i) else if z.val = 5 then decode (code j) else 1) w
      g * decode (code t) * g⁻¹
    else if k = 3 then
      let g := decode (code i) ^ n
      g * decode (code j) * g⁻¹
    else decode (code i)

def groupRun (w : List Int) (n : Nat) :
    Array Perm5 → List (Nat × Nat × Nat × Nat) → Array Perm5
  | state, [] => state
  | state, g :: gs => groupRun w n (state.push (groupValue w n state g)) gs

private theorem dm (a b : Code) : decode (packedOps.mul a b) = decode a * decode b := by
  rw [packed_ops_eq,decode_mul]
private theorem di (a : Code) : decode (packedOps.inv a) = (decode a)⁻¹ := by
  rw [packed_ops_eq,decode_inv]
private theorem d0 : decode (code 0) = 1 := decode_one
theorem decode_twoPower (a : Code) (n : Nat) : decode (twoPower a n) = decode a ^ n := by
  induction n with
  | zero => change decode (code 0) = decode a ^ 0; simp [d0]
  | succ n ih => change decode (packedOps.mul (twoPower a n) a) = decode a ^ (n+1)
                 rw [dm,ih,pow_succ]

private theorem dw (a : Fin 8 → Code) (w : List Int) :
    decode (readW packedOps a w) = readW (groupOps Perm5) (decode ∘ a) w := by
  induction w with
  | nil => exact d0
  | cons x xs ih =>
    simp only [readW,List.foldr_cons] at *
    rw [dm,ih]
    change decode (if x < 0 then _ else _) * _ = (if x < 0 then _ else _) * _
    split_ifs <;> simp [Function.comp_apply,di,groupOps]

private theorem value_sound (w : List Int) (n s : Nat) (state : Array Perm5)
    (h : ∀ i, decode (code (slot s i)) = state[i]?.getD 1)
    (g : Nat × Nat × Nat × Nat) :
    decode (planValue w n s g) = groupValue w n state g := by
  rcases g with ⟨k,i,j,t⟩
  simp only [planValue,groupValue,conjugateCode]
  split_ifs <;> simp only [dm,di,decode_twoPower,h,dw]
  have hh : (decode ∘ (fun z : Fin 8 => if z.val = 0 then code i else if z.val = 5 then code j else code 0)) =
      (fun z : Fin 8 => if z.val = 0 then decode (code i) else if z.val = 5 then decode (code j) else 1) := by
    funext z
    simp only [Function.comp_apply]
    split_ifs <;> simp [d0]
  rw [hh]

private theorem run_sound (w : List Int) (n : Nat)
    (gs : List (Nat × Nat × Nat × Nat)) (state : Array Perm5) (s : Nat)
    (bound : s < 64^state.size)
    (slots : ∀ i, decode (code (slot s i)) = state[i]?.getD 1) :
    ∀ i, decode (code (slot (runPlan w n state.size s gs) i)) =
      (groupRun w n state gs)[i]?.getD 1 := by
  induction gs generalizing state s with
  | nil => exact slots
  | cons g gs ih =>
    let c := planValue w n s g
    let s' := addSlot s state.size c.val
    let u := groupValue w n state g
    have hc : decode c = u := value_sound w n s state slots g
    have hSize : s'<64^(state.push u).size := by
      rw [Array.size_push]
      exact addSlot_bound _ _ _ bound (lt_trans c.isLt (by decide))
    have hs (i : Nat) : decode (code (slot s' i)) = (state.push u)[i]?.getD 1 := by
      rw [Array.getElem?_push]
      by_cases hi : i < state.size
      · simp [hi,Nat.ne_of_lt hi,s',slot_before _ _ _ _ hi,slots]
      · by_cases hij : i = state.size
        · subst i
          have h : code c.val = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
          simp [s',slot_at _ _ _ bound (lt_trans c.isLt (by decide)),h,hc]
        · have hab : state.size+1 ≤ i := by omega
          have hz : slot s' i = 0 := slot_above _ (state.size+1) _ (by simpa using hSize) hab
          simp [hi,hij,hz,d0]
    simpa only [runPlan,groupRun,Array.size_push] using ih (state.push u) s' hSize hs

def actualPairs (w : List Int) (n : Nat) : List (Perm5 × Perm5) :=
  let s := groupRun w n #[] planSix
  planSixRoots.map fun (i,j) => (s[i]?.getD 1,s[j]?.getD 1)

private theorem sound_roots (w : List Int) (n : Nat)
    (gs : List (Nat × Nat × Nat × Nat)) (rs : List (Nat × Nat)) :
    decodedPairs (rs.map fun (i,j) => (code (slot (runPlan w n 0 0 gs) i),code (slot (runPlan w n 0 0 gs) j))) =
      (rs.map fun (i,j) => ((groupRun w n #[] gs)[i]?.getD 1,(groupRun w n #[] gs)[j]?.getD 1)) := by
  have h (i : Nat) : decode (code (slot (runPlan w n 0 0 gs) i)) =
      (groupRun w n #[] gs)[i]?.getD 1 :=
    run_sound w n gs #[] 0 (by decide) (fun i => by simp [slot,d0]) i
  unfold decodedPairs
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  rcases p with ⟨i,j⟩
  exact Prod.ext (h i) (h j)

theorem plan_sound (w : List Int) (n : Nat) :
    decodedPairs (planPairs w n) = actualPairs w n :=
  sound_roots w n planSix planSixRoots

theorem no_group_return_plan_six (x : Perm5) :
    ¬ Returns (actualPairs survivingSkeleton 4) x x := by
  rw [← plan_sound]
  exact no_return_plan_six x

#print axioms plan_sound
#print axioms no_group_return_plan_six
end AK3.FactorLower
