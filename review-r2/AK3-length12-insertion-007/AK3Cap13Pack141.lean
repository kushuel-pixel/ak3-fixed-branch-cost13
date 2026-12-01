import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix567 : List Int := [1,1,1,1,1,-6]
private def w567_0 : List Int := [6,6,-1,6,6,1,1,1,1,1,1,-6]
private theorem k567_0 : ClosedSkeleton12 w567_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w567_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_0 28 (by decide +kernel))
private def w567_1 : List Int := [-1,6,6,6,6,1,1,1,1,1,1,-6]
private theorem k567_1 : ClosedSkeleton12 w567_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_2 : List Int := [1,1,6,-1,-1,-6,1,1,1,1,1,-6]
private theorem k567_2 : ClosedSkeleton12 w567_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_3 : List Int := [1,6,-1,-6,-1,-6,1,1,1,1,1,-6]
private theorem k567_3 : ClosedSkeleton12 w567_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_4 : List Int := [-6,-1,6,6,1,-6,1,1,1,1,1,-6]
private theorem k567_4 : ClosedSkeleton12 w567_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_5 : List Int := [-1,-6,-6,1,-6,-6,1,1,1,1,1,-6]
private theorem k567_5 : ClosedSkeleton12 w567_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_6 : List Int := [1,1,6,-1,-1,6,1,1,1,1,1,-6]
private theorem k567_6 : ClosedSkeleton12 w567_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_7 : List Int := [1,6,-1,-6,-1,6,1,1,1,1,1,-6]
private theorem k567_7 : ClosedSkeleton12 w567_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_8 : List Int := [-6,-1,6,6,1,6,1,1,1,1,1,-6]
private theorem k567_8 : ClosedSkeleton12 w567_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w567_9 : List Int := [-1,-6,-6,1,6,6,1,1,1,1,1,-6]
private theorem k567_9 : ClosedSkeleton12 w567_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w567_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w567_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w567_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w567_9 28 (by decide +kernel))
def bucket567 : List (List Int) := [w567_0,w567_1,w567_2,w567_3,w567_4,w567_5,w567_6,w567_7,w567_8,w567_9]
private theorem cov567 : dfaShardWords suffix567 6 = bucket567 := by decide +kernel
theorem close567 (v : List Int) (hv : v ∈ dfaShardWords suffix567 6) : ClosedSkeleton12 v := by
  rw [cov567] at hv
  simp only [bucket567,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k567_0
  · exact hv.symm ▸ k567_1
  · exact hv.symm ▸ k567_2
  · exact hv.symm ▸ k567_3
  · exact hv.symm ▸ k567_4
  · exact hv.symm ▸ k567_5
  · exact hv.symm ▸ k567_6
  · exact hv.symm ▸ k567_7
  · exact hv.symm ▸ k567_8
  · exact hv.symm ▸ k567_9
#print axioms close567
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix568 : List Int := [-6,1,1,1,1,-6]
private def w568_0 : List Int := [1,6,-1,-1,-1,-1,-6,1,1,1,1,-6]
private theorem k568_0 : ClosedSkeleton12 w568_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_1 : List Int := [-6,-6,1,6,-1,-1,-6,1,1,1,1,-6]
private theorem k568_1 : ClosedSkeleton12 w568_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_2 : List Int := [-1,-1,-6,-1,-6,-1,-6,1,1,1,1,-6]
private theorem k568_2 : ClosedSkeleton12 w568_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_3 : List Int := [-1,-1,-6,1,-6,-1,-6,1,1,1,1,-6]
private theorem k568_3 : ClosedSkeleton12 w568_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_4 : List Int := [-6,-6,-6,1,6,-1,-6,1,1,1,1,-6]
private theorem k568_4 : ClosedSkeleton12 w568_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_5 : List Int := [6,6,6,1,6,-1,-6,1,1,1,1,-6]
private theorem k568_5 : ClosedSkeleton12 w568_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_6 : List Int := [1,-6,-1,6,6,-1,-6,1,1,1,1,-6]
private theorem k568_6 : ClosedSkeleton12 w568_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_7 : List Int := [1,-6,1,6,6,-1,-6,1,1,1,1,-6]
private theorem k568_7 : ClosedSkeleton12 w568_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_8 : List Int := [-6,-1,-1,-6,-1,-6,-6,1,1,1,1,-6]
private theorem k568_8 : ClosedSkeleton12 w568_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_9 : List Int := [6,-1,-1,-6,1,-6,-6,1,1,1,1,-6]
private theorem k568_9 : ClosedSkeleton12 w568_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_10 : List Int := [-6,-1,-6,-1,-6,-6,-6,1,1,1,1,-6]
private theorem k568_10 : ClosedSkeleton12 w568_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w568_11 : List Int := [-1,6,1,1,-6,-6,-6,1,1,1,1,-6]
private theorem k568_11 : ClosedSkeleton12 w568_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w568_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w568_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w568_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w568_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w568_11 28 (by decide +kernel))
def bucket568 : List (List Int) := [w568_0,w568_1,w568_2,w568_3,w568_4,w568_5,w568_6,w568_7,w568_8,w568_9,w568_10,w568_11]
private theorem cov568 : dfaShardWords suffix568 6 = bucket568 := by decide +kernel
theorem close568 (v : List Int) (hv : v ∈ dfaShardWords suffix568 6) : ClosedSkeleton12 v := by
  rw [cov568] at hv
  simp only [bucket568,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k568_0
  · exact hv.symm ▸ k568_1
  · exact hv.symm ▸ k568_2
  · exact hv.symm ▸ k568_3
  · exact hv.symm ▸ k568_4
  · exact hv.symm ▸ k568_5
  · exact hv.symm ▸ k568_6
  · exact hv.symm ▸ k568_7
  · exact hv.symm ▸ k568_8
  · exact hv.symm ▸ k568_9
  · exact hv.symm ▸ k568_10
  · exact hv.symm ▸ k568_11
#print axioms close568
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix569 : List Int := [6,1,1,1,1,-6]
private def w569_0 : List Int := [-6,-6,1,-6,-1,-1,6,1,1,1,1,-6]
private theorem k569_0 : ClosedSkeleton12 w569_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_1 : List Int := [1,1,-6,-1,-6,-1,6,1,1,1,1,-6]
private theorem k569_1 : ClosedSkeleton12 w569_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w569_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_1 28 (by decide +kernel))
private def w569_2 : List Int := [-1,-6,-1,6,6,-1,6,1,1,1,1,-6]
private theorem k569_2 : ClosedSkeleton12 w569_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_2 28 (by decide +kernel))
private def w569_3 : List Int := [6,6,1,-6,1,1,6,1,1,1,1,-6]
private theorem k569_3 : ClosedSkeleton12 w569_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_4 : List Int := [1,6,1,-6,-6,1,6,1,1,1,1,-6]
private theorem k569_4 : ClosedSkeleton12 w569_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_4 28 (by decide +kernel))
private def w569_5 : List Int := [-1,-1,6,1,6,1,6,1,1,1,1,-6]
private theorem k569_5 : ClosedSkeleton12 w569_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w569_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w569_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w569_5 28 (by decide +kernel))
private def w569_6 : List Int := [-1,-1,-6,-6,-1,6,6,1,1,1,1,-6]
private theorem k569_6 : ClosedSkeleton12 w569_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_7 : List Int := [1,-6,-6,1,1,6,6,1,1,1,1,-6]
private theorem k569_7 : ClosedSkeleton12 w569_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_8 : List Int := [6,-1,-1,6,1,6,6,1,1,1,1,-6]
private theorem k569_8 : ClosedSkeleton12 w569_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_9 : List Int := [-6,-1,-6,-1,6,6,6,1,1,1,1,-6]
private theorem k569_9 : ClosedSkeleton12 w569_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w569_10 : List Int := [-1,6,1,1,6,6,6,1,1,1,1,-6]
private theorem k569_10 : ClosedSkeleton12 w569_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket569 : List (List Int) := [w569_0,w569_1,w569_2,w569_3,w569_4,w569_5,w569_6,w569_7,w569_8,w569_9,w569_10]
private theorem cov569 : dfaShardWords suffix569 6 = bucket569 := by decide +kernel
theorem close569 (v : List Int) (hv : v ∈ dfaShardWords suffix569 6) : ClosedSkeleton12 v := by
  rw [cov569] at hv
  simp only [bucket569,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k569_0
  · exact hv.symm ▸ k569_1
  · exact hv.symm ▸ k569_2
  · exact hv.symm ▸ k569_3
  · exact hv.symm ▸ k569_4
  · exact hv.symm ▸ k569_5
  · exact hv.symm ▸ k569_6
  · exact hv.symm ▸ k569_7
  · exact hv.symm ▸ k569_8
  · exact hv.symm ▸ k569_9
  · exact hv.symm ▸ k569_10
#print axioms close569
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix570 : List Int := [-1,-6,1,1,1,-6]
private def w570_0 : List Int := [-6,-1,6,-1,-1,-6,-1,-6,1,1,1,-6]
private theorem k570_0 : ClosedSkeleton12 w570_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_1 : List Int := [1,-6,-6,-6,-1,-6,-1,-6,1,1,1,-6]
private theorem k570_1 : ClosedSkeleton12 w570_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_2 : List Int := [1,6,6,6,-1,-6,-1,-6,1,1,1,-6]
private theorem k570_2 : ClosedSkeleton12 w570_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_3 : List Int := [-1,-6,-6,-6,1,-6,-1,-6,1,1,1,-6]
private theorem k570_3 : ClosedSkeleton12 w570_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_4 : List Int := [6,6,-1,6,1,-6,-1,-6,1,1,1,-6]
private theorem k570_4 : ClosedSkeleton12 w570_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_5 : List Int := [-1,6,6,6,1,-6,-1,-6,1,1,1,-6]
private theorem k570_5 : ClosedSkeleton12 w570_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w570_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w570_5 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w570_5 28 gates3 roots3) links3 = false
    have hp : readPairs w570_5 28 gates3 roots3 = [(code 24,code 5),(code 42,code 5),(code 58,code 27),(code 51,code 54),(code 16,code 11),(code 53,code 56),(code 24,code 51),(code 18,code 51),(code 35,code 12),(code 22,code 21),(code 42,code 41),(code 47,code 45),(code 24,code 22),(code 16,code 22),(code 38,code 3),(code 5,code 17),(code 18,code 59),(code 8,code 20)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w570_6 : List Int := [6,-1,-1,-1,-6,-6,-1,-6,1,1,1,-6]
private theorem k570_6 : ClosedSkeleton12 w570_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w570_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w570_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w570_6 28 (by decide +kernel))
private def w570_7 : List Int := [6,1,1,1,-6,-6,-1,-6,1,1,1,-6]
private theorem k570_7 : ClosedSkeleton12 w570_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_8 : List Int := [-1,-6,1,-6,-6,-6,-1,-6,1,1,1,-6]
private theorem k570_8 : ClosedSkeleton12 w570_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_9 : List Int := [6,-1,-6,-1,-1,6,-1,-6,1,1,1,-6]
private theorem k570_9 : ClosedSkeleton12 w570_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_10 : List Int := [6,-1,6,-1,-1,6,-1,-6,1,1,1,-6]
private theorem k570_10 : ClosedSkeleton12 w570_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_11 : List Int := [-6,-6,-1,-6,1,6,-1,-6,1,1,1,-6]
private theorem k570_11 : ClosedSkeleton12 w570_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w570_12 : List Int := [-6,-6,-1,6,1,6,-1,-6,1,1,1,-6]
private theorem k570_12 : ClosedSkeleton12 w570_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w570_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w570_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w570_12 28 (by decide +kernel))
private def w570_13 : List Int := [-1,-6,1,6,6,6,-1,-6,1,1,1,-6]
private theorem k570_13 : ClosedSkeleton12 w570_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket570 : List (List Int) := [w570_0,w570_1,w570_2,w570_3,w570_4,w570_5,w570_6,w570_7,w570_8,w570_9,w570_10,w570_11,w570_12,w570_13]
private theorem cov570 : dfaShardWords suffix570 6 = bucket570 := by decide +kernel
theorem close570 (v : List Int) (hv : v ∈ dfaShardWords suffix570 6) : ClosedSkeleton12 v := by
  rw [cov570] at hv
  simp only [bucket570,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k570_0
  · exact hv.symm ▸ k570_1
  · exact hv.symm ▸ k570_2
  · exact hv.symm ▸ k570_3
  · exact hv.symm ▸ k570_4
  · exact hv.symm ▸ k570_5
  · exact hv.symm ▸ k570_6
  · exact hv.symm ▸ k570_7
  · exact hv.symm ▸ k570_8
  · exact hv.symm ▸ k570_9
  · exact hv.symm ▸ k570_10
  · exact hv.symm ▸ k570_11
  · exact hv.symm ▸ k570_12
  · exact hv.symm ▸ k570_13
#print axioms close570
end AK3.Cost13.Batch
