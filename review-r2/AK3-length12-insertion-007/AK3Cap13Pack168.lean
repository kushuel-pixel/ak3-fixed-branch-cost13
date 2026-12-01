import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix675 : List Int := [1,1,1,1,-6,-6]
private def w675_0 : List Int := [6,-1,-1,-1,6,1,1,1,1,1,-6,-6]
private theorem k675_0 : ClosedSkeleton12 w675_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_1 : List Int := [6,1,1,1,6,1,1,1,1,1,-6,-6]
private theorem k675_1 : ClosedSkeleton12 w675_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w675_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_1 28 (by decide +kernel))
private def w675_2 : List Int := [-6,-1,-1,6,-1,-6,1,1,1,1,-6,-6]
private theorem k675_2 : ClosedSkeleton12 w675_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w675_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w675_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_2 28 (by decide +kernel))
private def w675_3 : List Int := [-6,-1,-1,6,1,-6,1,1,1,1,-6,-6]
private theorem k675_3 : ClosedSkeleton12 w675_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w675_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w675_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w675_3 28 (by decide +kernel))
private def w675_4 : List Int := [6,1,-6,-1,-6,-6,1,1,1,1,-6,-6]
private theorem k675_4 : ClosedSkeleton12 w675_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_5 : List Int := [6,6,1,-6,-6,-6,1,1,1,1,-6,-6]
private theorem k675_5 : ClosedSkeleton12 w675_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_6 : List Int := [6,-1,-1,-6,-1,6,1,1,1,1,-6,-6]
private theorem k675_6 : ClosedSkeleton12 w675_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_7 : List Int := [-6,1,6,-1,6,6,1,1,1,1,-6,-6]
private theorem k675_7 : ClosedSkeleton12 w675_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_8 : List Int := [-6,1,6,1,6,6,1,1,1,1,-6,-6]
private theorem k675_8 : ClosedSkeleton12 w675_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w675_9 : List Int := [6,6,1,6,6,6,1,1,1,1,-6,-6]
private theorem k675_9 : ClosedSkeleton12 w675_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket675 : List (List Int) := [w675_0,w675_1,w675_2,w675_3,w675_4,w675_5,w675_6,w675_7,w675_8,w675_9]
private theorem cov675 : dfaShardWords suffix675 6 = bucket675 := by decide +kernel
theorem close675 (v : List Int) (hv : v ∈ dfaShardWords suffix675 6) : ClosedSkeleton12 v := by
  rw [cov675] at hv
  simp only [bucket675,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k675_0
  · exact hv.symm ▸ k675_1
  · exact hv.symm ▸ k675_2
  · exact hv.symm ▸ k675_3
  · exact hv.symm ▸ k675_4
  · exact hv.symm ▸ k675_5
  · exact hv.symm ▸ k675_6
  · exact hv.symm ▸ k675_7
  · exact hv.symm ▸ k675_8
  · exact hv.symm ▸ k675_9
#print axioms close675
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix676 : List Int := [-6,1,1,1,-6,-6]
private def w676_0 : List Int := [1,-6,-1,6,-1,-1,-6,1,1,1,-6,-6]
private theorem k676_0 : ClosedSkeleton12 w676_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_1 : List Int := [1,-6,1,6,-1,-1,-6,1,1,1,-6,-6]
private theorem k676_1 : ClosedSkeleton12 w676_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_2 : List Int := [-1,6,6,1,6,-1,-6,1,1,1,-6,-6]
private theorem k676_2 : ClosedSkeleton12 w676_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w676_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_2 28 (by decide +kernel))
private def w676_3 : List Int := [-1,-6,1,6,1,1,-6,1,1,1,-6,-6]
private theorem k676_3 : ClosedSkeleton12 w676_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_4 : List Int := [-1,-1,-6,-6,-6,1,-6,1,1,1,-6,-6]
private theorem k676_4 : ClosedSkeleton12 w676_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w676_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_4 28 (by decide +kernel))
private def w676_5 : List Int := [1,6,6,-1,6,1,-6,1,1,1,-6,-6]
private theorem k676_5 : ClosedSkeleton12 w676_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_6 : List Int := [1,6,6,1,6,1,-6,1,1,1,-6,-6]
private theorem k676_6 : ClosedSkeleton12 w676_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_7 : List Int := [-1,-1,6,6,6,1,-6,1,1,1,-6,-6]
private theorem k676_7 : ClosedSkeleton12 w676_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w676_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w676_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w676_7 28 (by decide +kernel))
private def w676_8 : List Int := [-1,6,-1,-1,-1,-6,-6,1,1,1,-6,-6]
private theorem k676_8 : ClosedSkeleton12 w676_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w676_9 : List Int := [-1,6,1,1,1,-6,-6,1,1,1,-6,-6]
private theorem k676_9 : ClosedSkeleton12 w676_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket676 : List (List Int) := [w676_0,w676_1,w676_2,w676_3,w676_4,w676_5,w676_6,w676_7,w676_8,w676_9]
private theorem cov676 : dfaShardWords suffix676 6 = bucket676 := by decide +kernel
theorem close676 (v : List Int) (hv : v ∈ dfaShardWords suffix676 6) : ClosedSkeleton12 v := by
  rw [cov676] at hv
  simp only [bucket676,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k676_0
  · exact hv.symm ▸ k676_1
  · exact hv.symm ▸ k676_2
  · exact hv.symm ▸ k676_3
  · exact hv.symm ▸ k676_4
  · exact hv.symm ▸ k676_5
  · exact hv.symm ▸ k676_6
  · exact hv.symm ▸ k676_7
  · exact hv.symm ▸ k676_8
  · exact hv.symm ▸ k676_9
#print axioms close676
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix677 : List Int := [6,1,1,1,-6,-6]
private def w677_0 : List Int := [1,1,6,-1,-1,-1,6,1,1,1,-6,-6]
private theorem k677_0 : ClosedSkeleton12 w677_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w677_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_0 28 (by decide +kernel))
private def w677_1 : List Int := [1,6,-1,-6,-1,-1,6,1,1,1,-6,-6]
private theorem k677_1 : ClosedSkeleton12 w677_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_2 : List Int := [-1,-6,-6,1,-6,-1,6,1,1,1,-6,-6]
private theorem k677_2 : ClosedSkeleton12 w677_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w677_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_2 28 (by decide +kernel))
private def w677_3 : List Int := [-1,-6,-6,1,6,-1,6,1,1,1,-6,-6]
private theorem k677_3 : ClosedSkeleton12 w677_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w677_3 4 gates3 roots3) links3 = false
    have hp : readPairs w677_3 4 gates3 roots3 = [(code 7,code 26),(code 48,code 27),(code 13,code 6),(code 13,code 32),(code 23,code 26),(code 25,code 5),(code 1,code 48),(code 34,code 12),(code 43,code 28),(code 43,code 50),(code 44,code 48),(code 36,code 51),(code 40,code 34),(code 26,code 3),(code 30,code 37),(code 30,code 46),(code 57,code 34),(code 31,code 22)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w677_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_3 28 (by decide +kernel))
private def w677_4 : List Int := [1,1,6,1,1,1,6,1,1,1,-6,-6]
private theorem k677_4 : ClosedSkeleton12 w677_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_5 : List Int := [-1,6,1,-6,1,1,6,1,1,1,-6,-6]
private theorem k677_5 : ClosedSkeleton12 w677_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_6 : List Int := [-1,6,1,6,1,1,6,1,1,1,-6,-6]
private theorem k677_6 : ClosedSkeleton12 w677_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_7 : List Int := [1,-6,-6,-1,-6,1,6,1,1,1,-6,-6]
private theorem k677_7 : ClosedSkeleton12 w677_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_8 : List Int := [1,-6,-6,-6,1,6,6,1,1,1,-6,-6]
private theorem k677_8 : ClosedSkeleton12 w677_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w677_9 : List Int := [1,6,6,6,1,6,6,1,1,1,-6,-6]
private theorem k677_9 : ClosedSkeleton12 w677_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w677_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w677_9 28 (by decide +kernel))
def bucket677 : List (List Int) := [w677_0,w677_1,w677_2,w677_3,w677_4,w677_5,w677_6,w677_7,w677_8,w677_9]
private theorem cov677 : dfaShardWords suffix677 6 = bucket677 := by decide +kernel
theorem close677 (v : List Int) (hv : v ∈ dfaShardWords suffix677 6) : ClosedSkeleton12 v := by
  rw [cov677] at hv
  simp only [bucket677,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k677_0
  · exact hv.symm ▸ k677_1
  · exact hv.symm ▸ k677_2
  · exact hv.symm ▸ k677_3
  · exact hv.symm ▸ k677_4
  · exact hv.symm ▸ k677_5
  · exact hv.symm ▸ k677_6
  · exact hv.symm ▸ k677_7
  · exact hv.symm ▸ k677_8
  · exact hv.symm ▸ k677_9
#print axioms close677
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix678 : List Int := [-1,-6,1,1,-6,-6]
private def w678_0 : List Int := [6,6,-1,-6,-6,-1,-1,-6,1,1,-6,-6]
private theorem k678_0 : ClosedSkeleton12 w678_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w678_1 : List Int := [6,1,-6,-6,-1,-6,-1,-6,1,1,-6,-6]
private theorem k678_1 : ClosedSkeleton12 w678_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w678_2 : List Int := [-1,6,-1,6,1,-6,-1,-6,1,1,-6,-6]
private theorem k678_2 : ClosedSkeleton12 w678_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w678_3 : List Int := [1,6,6,-1,-6,-6,-1,-6,1,1,-6,-6]
private theorem k678_3 : ClosedSkeleton12 w678_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w678_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w678_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w678_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w678_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w678_3 28 (by decide +kernel))
private def w678_4 : List Int := [1,6,6,1,-6,-6,-1,-6,1,1,-6,-6]
private theorem k678_4 : ClosedSkeleton12 w678_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w678_5 : List Int := [-1,-1,-6,-1,-1,6,-1,-6,1,1,-6,-6]
private theorem k678_5 : ClosedSkeleton12 w678_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w678_6 : List Int := [-1,-1,-6,1,1,6,-1,-6,1,1,-6,-6]
private theorem k678_6 : ClosedSkeleton12 w678_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket678 : List (List Int) := [w678_0,w678_1,w678_2,w678_3,w678_4,w678_5,w678_6]
private theorem cov678 : dfaShardWords suffix678 6 = bucket678 := by decide +kernel
theorem close678 (v : List Int) (hv : v ∈ dfaShardWords suffix678 6) : ClosedSkeleton12 v := by
  rw [cov678] at hv
  simp only [bucket678,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k678_0
  · exact hv.symm ▸ k678_1
  · exact hv.symm ▸ k678_2
  · exact hv.symm ▸ k678_3
  · exact hv.symm ▸ k678_4
  · exact hv.symm ▸ k678_5
  · exact hv.symm ▸ k678_6
#print axioms close678
end AK3.Cost13.Batch
