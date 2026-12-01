import AK3FactorDfaFirst
import AK3FactorDfaData1
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0

def M1 : Machine := ⟨pairs1,states1,edges1,flags1,reps1,720,6⟩

theorem seed1 : 0 < M1.size ∧ key M1.pairs [] = stateKey M1 0 := by decide +kernel
theorem cover1 : gateCovered M1.pairs gates1 :=
  coverFromBool M1.pairs gates1 (by decide +kernel)

def slice1 (j : Nat) : Bool :=
  (List.range' (10*j) 10).all (checkState M1 gates1 roots1 links1)

theorem cert1 (h : ∀ j < 72, slice1 j = true) :
    ∀ s < M1.size, checkState M1 gates1 roots1 links1 s = true := by
  intro s hs
  change s < 720 at hs
  have hb : s/10 < 72 := by omega
  have hm : s ∈ List.range' (10*(s/10)) 10 := by rw [List.mem_range']; exact ⟨s%10,by omega,by omega⟩
  exact List.all_eq_true.mp (h (s/10) hb) s hm

theorem second_from_dfa (h : ∀ j < 72, slice1 j = true) (w : List Int)
    (hw : inAlphabet w) (r : Nat) : second w r = output M1 (runMachine M1 w) (r%6) :=
  output_correct M1 gates1 roots1 links1 seed1 cover1 (cert1 h) w hw (r%6) (Nat.mod_lt _ (by decide))

#print axioms second_from_dfa
end AK3.FactorLower.Shortlist
