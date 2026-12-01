import AK3FactorThirdTags
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0

def cutBit (mask i k : Nat) : Bool := mask.testBit (5*i+k)

def checkWordCut (w : List Int) (mask i : Nat) : Bool :=
  (List.range 5).all (fun k => if cutBit mask i k then rejects w (4+6*k) else true)

def checkSlice (ws : List (List Int)) (mask lo n : Nat) : Bool :=
  (List.range' lo n).all (fun i => checkWordCut (ws[i]?.getD []) mask i)

theorem check_word_sound (w : List Int) (mask i : Nat)
    (h : checkWordCut w mask i = true) (k : Nat) (hk : k < 5)
    (hc : cutBit mask i k = true) :
    third w (4+6*k) = false := by
  have hy := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  apply rejects_sound
  simpa only [hc,ite_true] using hy

#print axioms check_word_sound
end AK3.FactorLower.Shortlist
