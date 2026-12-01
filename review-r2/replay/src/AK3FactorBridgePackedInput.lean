import AK3FactorBridgeInputPower
import AK3FactorBridgeInputShape
import AK3FactorBridgePackedReplay
import AK3FactorLowerAssignments

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower AK3.LabelReplay AK3.LabelReplay.Grounding
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 20000

def packLetter : Signed → Int
  | (.first,true) => 1 | (.first,false) => -1
  | (.middle,true) => 2 | (.middle,false) => -2
  | (.last,true) => 6 | (.last,false) => -6

def packedSkeleton (w : List Signed) : List Int := (skeleton w).map packLetter
def packedPower (w : List Signed) : Nat := (middleSum w % 30).toNat
def liftedInput (w : List Signed) : B := readGroup gen (w.map packLetter)

def tupleLetters (i : Nat) : Letter → Perm5
  | .first => decode (tuple i 0)
  | .middle => decode (tuple i 1)
  | .last => decode (tuple i 5)

private theorem read_lifted_input (i : Nat) (w : List Signed) :
    liftArray (tuple i) (liftedInput w) = readLetters (tupleLetters i) w := by
  induction w with
  | nil => exact map_one _
  | cons p w ih =>
    rcases p with ⟨l,s⟩
    change liftArray (tuple i) (signed gen (packLetter (l,s)) * liftedInput w) =
      (if s then tupleLetters i l else (tupleLetters i l)⁻¹) * readLetters (tupleLetters i) w
    rw [map_mul,ih]
    cases l <;> cases s <;> simp [packLetter,signed,gen,lift_gen,tupleLetters]

private def fl (a b : Code) : Letter → Perm5
  | .first => decode a
  | .middle => 1
  | .last => decode b

private def ph (a b : Code) (z : Fin 8) : Perm5 :=
  if z.val = 0 then decode a else if z.val = 5 then decode b else 1

private def pidx (i : Int) : Fin 8 := ⟨(i.natAbs-1)%8,Nat.mod_lt _ (by decide)⟩

private theorem pack_head (a b : Code) (l : Letter) (s : Bool) :
    (if packLetter (l,s) < 0 then (ph a b (pidx (packLetter (l,s))))⁻¹
      else ph a b (pidx (packLetter (l,s)))) =
    (if s then fl a b l else (fl a b l)⁻¹) := by
  cases l <;> cases s <;>
    simp only [packLetter,pidx,ph,fl,Fin.val_mk,
      show ¬ ((1 : Int) < 0) by decide,show ((-1 : Int) < 0) by decide,
      show ¬ ((2 : Int) < 0) by decide,show ((-2 : Int) < 0) by decide,
      show ¬ ((6 : Int) < 0) by decide,show ((-6 : Int) < 0) by decide,
      show ((Int.natAbs (1 : Int)-1)%8) = 0 from rfl,
      show ((Int.natAbs (-1 : Int)-1)%8) = 0 from rfl,
      show ((Int.natAbs (2 : Int)-1)%8) = 1 from rfl,
      show ((Int.natAbs (-2 : Int)-1)%8) = 1 from rfl,
      show ((Int.natAbs (6 : Int)-1)%8) = 5 from rfl,
      show ((Int.natAbs (-6 : Int)-1)%8) = 5 from rfl,
      show ¬ ((1:Nat)=0) by decide,show ¬ ((1:Nat)=5) by decide,
      show ¬ ((5:Nat)=0) by decide,ite_true,ite_false,Bool.false_eq_true]

private theorem read_pack_assignment (a b : Code) (w : List Signed) :
    readW (groupOps Perm5) (ph a b) (w.map packLetter) = readLetters (fl a b) w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨l,s⟩
    let z := packLetter (l,s)
    change (if z < 0 then (ph a b (pidx z))⁻¹ else ph a b (pidx z)) *
        readW (groupOps Perm5) (ph a b) (w.map packLetter) =
      (if s then fl a b l else (fl a b l)⁻¹) * readLetters (fl a b) w
    exact congrArg₂ (· * ·) (pack_head a b l s) ih

private theorem val_code (c : Code) : code c.val = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)

private theorem pow_input (w : List Signed) (a : Code) :
    decode a ^ middleSum w = decode a ^ packedPower w := by
  rw [zpow_residue _ _ (perm_power30 a)]
  have h : 0 ≤ middleSum w % 30 := Int.emod_nonneg _ (by decide)
  have he := Int.toNat_of_nonneg h
  rw [← he,zpow_natCast]
  rfl

private theorem decoded_zero : decode (code 0) = 1 := decode_one

private theorem a_input (i : Nat) (w : List Signed)
    (hm : tuple i 1 = code 0) :
    liftArray (tuple i) (liftedInput w) =
      readW (groupOps Perm5)
      (fun z => if z.val = 0 then decode (tuple i 0) else if z.val = 5 then decode (tuple i 5) else 1)
      (packedSkeleton w) := by
  rw [read_lifted_input,read_erase_middle _ _ (by simpa only [tupleLetters,hm] using decoded_zero)]
  change readLetters (tupleLetters i) (skeleton w) =
    readW (groupOps Perm5) (ph (tuple i 0) (tuple i 5)) ((skeleton w).map packLetter)
  rw [read_pack_assignment]
  congr 1
  funext l
  cases l <;> simp only [fl,tupleLetters,hm,show decode (code 0) = 1 from decode_one]

private theorem b_input (i : Nat) (w : List Signed)
    (ha : tuple i 0 = code 0) (hc : tuple i 5 = code 0) :
    liftArray (tuple i) (liftedInput w) = decode (tuple i 1) ^ packedPower w := by
  rw [read_lifted_input,read_as_middle_power _ _ (by simpa only [tupleLetters,ha] using decoded_zero)
    (by simpa only [tupleLetters,hc] using decoded_zero)]
  exact pow_input w (tuple i 1)

theorem packed_qexpr (i : Nat) (w : List Signed) (ok : splitQ i = true) :
    ev (packedEnv (packedSkeleton w) (packedPower w)) (qExpr i) = knownAt (liftedInput w) i := by
  unfold knownAt
  rw [target_read]
  let a := tuple i 0
  let b := tuple i 1
  let c := tuple i 5
  let t := readW codeOps (tuple i) tWord
  change ev _ (if t.val = 0 then ez else if b.val ≠ 0 then .exponent b t
    else if a.val = 0 ∧ c.val = 0 then .lit t else .skeleton a c t) =
    liftArray (tuple i) (liftedInput w) * decode t * (liftArray (tuple i) (liftedInput w))⁻¹
  have hz : ∀ u : Code, u.val = 0 → u = code 0 := fun u h => Fin.ext h
  change (t.val == 0 || b.val == 0 || (a.val == 0 && c.val == 0)) = true at ok
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  by_cases ht : t.val = 0
  · rw [ite_eq_left ht,ev_zero,hz t ht,show decode (code 0) = 1 from decode_one,mul_one,mul_inv_cancel]
  · rw [ite_eq_right ht]
    by_cases hb : b.val = 0
    · rw [ite_eq_right (not_not_intro hb)]
      by_cases hac : a.val = 0 ∧ c.val = 0
      · rw [ite_eq_left hac,ev,b_input i w (hz a hac.1) (hz c hac.2)]
        change decode t = decode b ^ packedPower w * decode t * (decode b ^ packedPower w)⁻¹
        simp only [show decode b = 1 from (congrArg decode (hz b hb)).trans decode_one,
          one_pow,one_mul,inv_one,mul_one]
      · rw [ite_eq_right hac,ev,a_input i w (hz b hb)]
        rfl
    · have hac : a.val = 0 ∧ c.val = 0 := by
        rcases ok with (h|h)|h
        · exact (ht h).elim
        · exact (hb h).elim
        · exact h
      rw [ite_eq_left hb,ev,b_input i w (hz a hac.1) (hz c hac.2)]
      rfl

#print axioms packed_qexpr
end
end AK3.FactorBridge
