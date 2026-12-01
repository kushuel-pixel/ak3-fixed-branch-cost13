import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix207 : List Int := [-1,-1,6,1,6,-1]
private def w207_0 : List Int := [6,6,-1,6,6,-1,-1,-1,6,1,6,-1]
private theorem k207_0 : ClosedSkeleton12 w207_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w207_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w207_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w207_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w207_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w207_0 28 (by decide +kernel))
private def w207_1 : List Int := [-1,6,6,6,6,-1,-1,-1,6,1,6,-1]
private theorem k207_1 : ClosedSkeleton12 w207_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_2 : List Int := [1,-6,-1,-6,-1,-6,-1,-1,6,1,6,-1]
private theorem k207_2 : ClosedSkeleton12 w207_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_3 : List Int := [1,-6,1,-6,-1,-6,-1,-1,6,1,6,-1]
private theorem k207_3 : ClosedSkeleton12 w207_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_4 : List Int := [-1,-1,6,1,1,-6,-1,-1,6,1,6,-1]
private theorem k207_4 : ClosedSkeleton12 w207_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_5 : List Int := [6,1,-6,-6,1,-6,-1,-1,6,1,6,-1]
private theorem k207_5 : ClosedSkeleton12 w207_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_6 : List Int := [-1,-6,-1,-6,-1,6,-1,-1,6,1,6,-1]
private theorem k207_6 : ClosedSkeleton12 w207_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_7 : List Int := [-6,1,6,6,-1,6,-1,-1,6,1,6,-1]
private theorem k207_7 : ClosedSkeleton12 w207_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_8 : List Int := [1,6,1,6,1,6,-1,-1,6,1,6,-1]
private theorem k207_8 : ClosedSkeleton12 w207_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_9 : List Int := [6,1,6,6,1,6,-1,-1,6,1,6,-1]
private theorem k207_9 : ClosedSkeleton12 w207_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w207_10 : List Int := [1,-6,-6,-1,6,6,-1,-1,6,1,6,-1]
private theorem k207_10 : ClosedSkeleton12 w207_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket207 : List (List Int) := [w207_0,w207_1,w207_2,w207_3,w207_4,w207_5,w207_6,w207_7,w207_8,w207_9,w207_10]
private theorem cov207 : dfaShardWords suffix207 6 = bucket207 := by decide +kernel
theorem close207 (v : List Int) (hv : v ∈ dfaShardWords suffix207 6) : ClosedSkeleton12 v := by
  rw [cov207] at hv
  simp only [bucket207,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k207_0
  · exact hv.symm ▸ k207_1
  · exact hv.symm ▸ k207_2
  · exact hv.symm ▸ k207_3
  · exact hv.symm ▸ k207_4
  · exact hv.symm ▸ k207_5
  · exact hv.symm ▸ k207_6
  · exact hv.symm ▸ k207_7
  · exact hv.symm ▸ k207_8
  · exact hv.symm ▸ k207_9
  · exact hv.symm ▸ k207_10
#print axioms close207
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix208 : List Int := [-6,-1,6,1,6,-1]
private def w208_0 : List Int := [6,6,-1,-6,-1,-1,-6,-1,6,1,6,-1]
private theorem k208_0 : ClosedSkeleton12 w208_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_1 : List Int := [-1,-1,6,-1,-6,-1,-6,-1,6,1,6,-1]
private theorem k208_1 : ClosedSkeleton12 w208_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w208_1 4 gates3 roots3) links3 = false
    have hp : readPairs w208_1 4 gates3 roots3 = [(code 0,code 41),(code 35,code 57),(code 25,code 8),(code 25,code 23),(code 47,code 6),(code 16,code 11),(code 0,code 59),(code 38,code 23),(code 36,code 53),(code 36,code 44),(code 8,code 28),(code 42,code 41),(code 0,code 11),(code 58,code 44),(code 31,code 47),(code 31,code 57),(code 53,code 37),(code 18,code 59)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_1 28 (by decide +kernel))
private def w208_2 : List Int := [1,6,-1,6,6,-1,-6,-1,6,1,6,-1]
private theorem k208_2 : ClosedSkeleton12 w208_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_3 : List Int := [-1,6,1,1,1,1,-6,-1,6,1,6,-1]
private theorem k208_3 : ClosedSkeleton12 w208_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w208_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_3 28 (by decide +kernel))
private def w208_4 : List Int := [-6,-6,-6,-1,6,1,-6,-1,6,1,6,-1]
private theorem k208_4 : ClosedSkeleton12 w208_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_5 : List Int := [6,6,6,-1,6,1,-6,-1,6,1,6,-1]
private theorem k208_5 : ClosedSkeleton12 w208_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_6 : List Int := [-1,-6,-6,-1,-1,-6,-6,-1,6,1,6,-1]
private theorem k208_6 : ClosedSkeleton12 w208_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_7 : List Int := [-6,1,1,-6,1,-6,-6,-1,6,1,6,-1]
private theorem k208_7 : ClosedSkeleton12 w208_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_7 28 (by decide +kernel))
private def w208_8 : List Int := [1,1,-6,-6,1,-6,-6,-1,6,1,6,-1]
private theorem k208_8 : ClosedSkeleton12 w208_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w208_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w208_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w208_8 28 (by decide +kernel))
private def w208_9 : List Int := [-1,6,-1,-1,-6,-6,-6,-1,6,1,6,-1]
private theorem k208_9 : ClosedSkeleton12 w208_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w208_10 : List Int := [-6,-1,-6,1,-6,-6,-6,-1,6,1,6,-1]
private theorem k208_10 : ClosedSkeleton12 w208_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket208 : List (List Int) := [w208_0,w208_1,w208_2,w208_3,w208_4,w208_5,w208_6,w208_7,w208_8,w208_9,w208_10]
private theorem cov208 : dfaShardWords suffix208 6 = bucket208 := by decide +kernel
theorem close208 (v : List Int) (hv : v ∈ dfaShardWords suffix208 6) : ClosedSkeleton12 v := by
  rw [cov208] at hv
  simp only [bucket208,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k208_0
  · exact hv.symm ▸ k208_1
  · exact hv.symm ▸ k208_2
  · exact hv.symm ▸ k208_3
  · exact hv.symm ▸ k208_4
  · exact hv.symm ▸ k208_5
  · exact hv.symm ▸ k208_6
  · exact hv.symm ▸ k208_7
  · exact hv.symm ▸ k208_8
  · exact hv.symm ▸ k208_9
  · exact hv.symm ▸ k208_10
#print axioms close208
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix209 : List Int := [6,-1,6,1,6,-1]
private def w209_0 : List Int := [6,6,-1,-6,-1,-1,6,-1,6,1,6,-1]
private theorem k209_0 : ClosedSkeleton12 w209_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_1 : List Int := [-1,-1,6,-1,-6,-1,6,-1,6,1,6,-1]
private theorem k209_1 : ClosedSkeleton12 w209_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_2 : List Int := [1,6,-1,6,6,-1,6,-1,6,1,6,-1]
private theorem k209_2 : ClosedSkeleton12 w209_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_3 : List Int := [-1,6,1,1,1,1,6,-1,6,1,6,-1]
private theorem k209_3 : ClosedSkeleton12 w209_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w209_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_3 28 (by decide +kernel))
private def w209_4 : List Int := [-6,-6,-6,-1,6,1,6,-1,6,1,6,-1]
private theorem k209_4 : ClosedSkeleton12 w209_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_4 28 (by decide +kernel))
private def w209_5 : List Int := [6,6,6,-1,6,1,6,-1,6,1,6,-1]
private theorem k209_5 : ClosedSkeleton12 w209_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_6 : List Int := [-1,-6,-6,-1,-1,6,6,-1,6,1,6,-1]
private theorem k209_6 : ClosedSkeleton12 w209_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w209_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_6 28 (by decide +kernel))
private def w209_7 : List Int := [-6,1,1,-6,1,6,6,-1,6,1,6,-1]
private theorem k209_7 : ClosedSkeleton12 w209_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_8 : List Int := [1,1,-6,-6,1,6,6,-1,6,1,6,-1]
private theorem k209_8 : ClosedSkeleton12 w209_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_9 : List Int := [-1,6,-1,-1,6,6,6,-1,6,1,6,-1]
private theorem k209_9 : ClosedSkeleton12 w209_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w209_10 : List Int := [-6,-1,-6,1,6,6,6,-1,6,1,6,-1]
private theorem k209_10 : ClosedSkeleton12 w209_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w209_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w209_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w209_10 28 (by decide +kernel))
def bucket209 : List (List Int) := [w209_0,w209_1,w209_2,w209_3,w209_4,w209_5,w209_6,w209_7,w209_8,w209_9,w209_10]
private theorem cov209 : dfaShardWords suffix209 6 = bucket209 := by decide +kernel
theorem close209 (v : List Int) (hv : v ∈ dfaShardWords suffix209 6) : ClosedSkeleton12 v := by
  rw [cov209] at hv
  simp only [bucket209,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k209_0
  · exact hv.symm ▸ k209_1
  · exact hv.symm ▸ k209_2
  · exact hv.symm ▸ k209_3
  · exact hv.symm ▸ k209_4
  · exact hv.symm ▸ k209_5
  · exact hv.symm ▸ k209_6
  · exact hv.symm ▸ k209_7
  · exact hv.symm ▸ k209_8
  · exact hv.symm ▸ k209_9
  · exact hv.symm ▸ k209_10
#print axioms close209
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix210 : List Int := [1,1,6,1,6,-1]
private def w210_0 : List Int := [6,6,-1,6,6,1,1,1,6,1,6,-1]
private theorem k210_0 : ClosedSkeleton12 w210_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_1 : List Int := [-1,6,6,6,6,1,1,1,6,1,6,-1]
private theorem k210_1 : ClosedSkeleton12 w210_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_2 : List Int := [1,1,6,-1,-1,-6,1,1,6,1,6,-1]
private theorem k210_2 : ClosedSkeleton12 w210_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_3 : List Int := [1,6,-1,-6,-1,-6,1,1,6,1,6,-1]
private theorem k210_3 : ClosedSkeleton12 w210_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_4 : List Int := [-6,-1,6,6,1,-6,1,1,6,1,6,-1]
private theorem k210_4 : ClosedSkeleton12 w210_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_5 : List Int := [-1,-6,-6,1,-6,-6,1,1,6,1,6,-1]
private theorem k210_5 : ClosedSkeleton12 w210_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_6 : List Int := [1,1,6,-1,-1,6,1,1,6,1,6,-1]
private theorem k210_6 : ClosedSkeleton12 w210_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_7 : List Int := [1,6,-1,-6,-1,6,1,1,6,1,6,-1]
private theorem k210_7 : ClosedSkeleton12 w210_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_8 : List Int := [-6,-1,6,6,1,6,1,1,6,1,6,-1]
private theorem k210_8 : ClosedSkeleton12 w210_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w210_9 : List Int := [-1,-6,-6,1,6,6,1,1,6,1,6,-1]
private theorem k210_9 : ClosedSkeleton12 w210_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket210 : List (List Int) := [w210_0,w210_1,w210_2,w210_3,w210_4,w210_5,w210_6,w210_7,w210_8,w210_9]
private theorem cov210 : dfaShardWords suffix210 6 = bucket210 := by decide +kernel
theorem close210 (v : List Int) (hv : v ∈ dfaShardWords suffix210 6) : ClosedSkeleton12 v := by
  rw [cov210] at hv
  simp only [bucket210,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k210_0
  · exact hv.symm ▸ k210_1
  · exact hv.symm ▸ k210_2
  · exact hv.symm ▸ k210_3
  · exact hv.symm ▸ k210_4
  · exact hv.symm ▸ k210_5
  · exact hv.symm ▸ k210_6
  · exact hv.symm ▸ k210_7
  · exact hv.symm ▸ k210_8
  · exact hv.symm ▸ k210_9
#print axioms close210
end AK3.Cost13.Batch
