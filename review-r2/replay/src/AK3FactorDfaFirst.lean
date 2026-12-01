import AK3FactorDfaCore
import AK3FactorDfaData0
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def M0 : Machine := ⟨pairs0,states0,edges0,flags0,reps0,300,2⟩

theorem seed0 : 0 < M0.size ∧ key M0.pairs [] = stateKey M0 0 := by decide +kernel

def gateCoverBool (ps : List (Nat × Nat)) (gs : List Gate) : Bool :=
  gs.all fun g => if g.1 = 2 then ps.contains (g.2.1,g.2.2.1) else true

theorem coverFromBool (ps : List (Nat × Nat)) (gs : List Gate)
    (h : gateCoverBool ps gs = true) : gateCovered ps gs := by
  intro g hg ht
  have hh := List.all_eq_true.mp h g hg
  simpa [ht] using hh

theorem cover0 : gateCovered M0.pairs gates0 :=
  coverFromBool M0.pairs gates0 (by decide +kernel)

def slice0 (j : Nat) : Bool :=
  (List.range' (10*j) 10).all (checkState M0 gates0 roots0 links0)

theorem cert0 (h : ∀ j < 30, slice0 j = true) :
    ∀ s < M0.size, checkState M0 gates0 roots0 links0 s = true := by
  intro s hs
  change s < 300 at hs
  have hb : s/10 < 30 := by omega
  have hm : s ∈ List.range' (10*(s/10)) 10 := by rw [List.mem_range']; exact ⟨s%10,by omega,by omega⟩
  exact List.all_eq_true.mp (h (s/10) hb) s hm

theorem first_from_dfa (h : ∀ j < 30, slice0 j = true) (w : List Int)
    (hw : inAlphabet w) (r : Nat) : first w r = output M0 (runMachine M0 w) (r%2) :=
  output_correct M0 gates0 roots0 links0 seed0 cover0 (cert0 h) w hw (r%2) (Nat.mod_lt _ (by decide))

#print axioms first_from_dfa
end AK3.FactorLower.Shortlist
