import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix679 : List Int := [1,-6,1,1,-6,-6]
private def w679_0 : List Int := [6,1,6,-1,-6,1,1,-6,1,1,-6,-6]
private theorem k679_0 : ClosedSkeleton12 w679_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w679_1 : List Int := [1,-6,-1,-1,6,1,1,-6,1,1,-6,-6]
private theorem k679_1 : ClosedSkeleton12 w679_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w679_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w679_1 28 (by decide +kernel))
private def w679_2 : List Int := [1,-6,1,1,6,1,1,-6,1,1,-6,-6]
private theorem k679_2 : ClosedSkeleton12 w679_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w679_3 : List Int := [-1,6,1,-6,-1,-6,1,-6,1,1,-6,-6]
private theorem k679_3 : ClosedSkeleton12 w679_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w679_4 : List Int := [-1,6,1,6,-1,-6,1,-6,1,1,-6,-6]
private theorem k679_4 : ClosedSkeleton12 w679_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w679_5 : List Int := [1,6,-1,-6,1,-6,1,-6,1,1,-6,-6]
private theorem k679_5 : ClosedSkeleton12 w679_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w679_6 : List Int := [6,6,1,1,-6,-6,1,-6,1,1,-6,-6]
private theorem k679_6 : ClosedSkeleton12 w679_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w679_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w679_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w679_6 28 (by decide +kernel))
private def w679_7 : List Int := [-6,-1,-1,-1,-1,6,1,-6,1,1,-6,-6]
private theorem k679_7 : ClosedSkeleton12 w679_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket679 : List (List Int) := [w679_0,w679_1,w679_2,w679_3,w679_4,w679_5,w679_6,w679_7]
private theorem cov679 : dfaShardWords suffix679 6 = bucket679 := by decide +kernel
theorem close679 (v : List Int) (hv : v ∈ dfaShardWords suffix679 6) : ClosedSkeleton12 v := by
  rw [cov679] at hv
  simp only [bucket679,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k679_0
  · exact hv.symm ▸ k679_1
  · exact hv.symm ▸ k679_2
  · exact hv.symm ▸ k679_3
  · exact hv.symm ▸ k679_4
  · exact hv.symm ▸ k679_5
  · exact hv.symm ▸ k679_6
  · exact hv.symm ▸ k679_7
#print axioms close679
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix680 : List Int := [-6,-6,1,1,-6,-6]
private def w680_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,-6,1,1,-6,-6]
private theorem k680_0 : ClosedSkeleton12 w680_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_1 : List Int := [-6,-6,-1,6,-1,-1,-6,-6,1,1,-6,-6]
private theorem k680_1 : ClosedSkeleton12 w680_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_2 : List Int := [-1,-1,6,1,-6,-1,-6,-6,1,1,-6,-6]
private theorem k680_2 : ClosedSkeleton12 w680_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_3 : List Int := [6,1,-6,-6,-6,-1,-6,-6,1,1,-6,-6]
private theorem k680_3 : ClosedSkeleton12 w680_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w680_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w680_3 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w680_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_3 28 (by decide +kernel))
private def w680_4 : List Int := [1,6,1,6,6,-1,-6,-6,1,1,-6,-6]
private theorem k680_4 : ClosedSkeleton12 w680_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_5 : List Int := [6,1,6,6,6,-1,-6,-6,1,1,-6,-6]
private theorem k680_5 : ClosedSkeleton12 w680_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_6 : List Int := [6,-1,-6,-6,-6,1,-6,-6,1,1,-6,-6]
private theorem k680_6 : ClosedSkeleton12 w680_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_6 28 (by decide +kernel))
private def w680_7 : List Int := [6,-1,6,6,6,1,-6,-6,1,1,-6,-6]
private theorem k680_7 : ClosedSkeleton12 w680_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_8 : List Int := [6,6,-1,-1,-1,-6,-6,-6,1,1,-6,-6]
private theorem k680_8 : ClosedSkeleton12 w680_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_8 28 (by decide +kernel))
private def w680_9 : List Int := [-1,6,6,-1,-1,-6,-6,-6,1,1,-6,-6]
private theorem k680_9 : ClosedSkeleton12 w680_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_10 : List Int := [6,6,1,1,1,-6,-6,-6,1,1,-6,-6]
private theorem k680_10 : ClosedSkeleton12 w680_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_11 : List Int := [1,1,6,6,1,-6,-6,-6,1,1,-6,-6]
private theorem k680_11 : ClosedSkeleton12 w680_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w680_12 : List Int := [-6,-1,6,1,-6,-6,-6,-6,1,1,-6,-6]
private theorem k680_12 : ClosedSkeleton12 w680_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w680_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w680_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w680_12 28 (by decide +kernel))
def bucket680 : List (List Int) := [w680_0,w680_1,w680_2,w680_3,w680_4,w680_5,w680_6,w680_7,w680_8,w680_9,w680_10,w680_11,w680_12]
private theorem cov680 : dfaShardWords suffix680 6 = bucket680 := by decide +kernel
theorem close680 (v : List Int) (hv : v ∈ dfaShardWords suffix680 6) : ClosedSkeleton12 v := by
  rw [cov680] at hv
  simp only [bucket680,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k680_0
  · exact hv.symm ▸ k680_1
  · exact hv.symm ▸ k680_2
  · exact hv.symm ▸ k680_3
  · exact hv.symm ▸ k680_4
  · exact hv.symm ▸ k680_5
  · exact hv.symm ▸ k680_6
  · exact hv.symm ▸ k680_7
  · exact hv.symm ▸ k680_8
  · exact hv.symm ▸ k680_9
  · exact hv.symm ▸ k680_10
  · exact hv.symm ▸ k680_11
  · exact hv.symm ▸ k680_12
#print axioms close680
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix681 : List Int := [-1,6,1,1,-6,-6]
private def w681_0 : List Int := [6,6,6,6,-1,-1,-1,6,1,1,-6,-6]
private theorem k681_0 : ClosedSkeleton12 w681_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_1 : List Int := [-6,-6,-1,-6,-6,-1,-1,6,1,1,-6,-6]
private theorem k681_1 : ClosedSkeleton12 w681_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w681_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_1 28 (by decide +kernel))
private def w681_2 : List Int := [-6,-6,-1,6,6,-1,-1,6,1,1,-6,-6]
private theorem k681_2 : ClosedSkeleton12 w681_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_3 : List Int := [-1,-1,6,-1,-1,-6,-1,6,1,1,-6,-6]
private theorem k681_3 : ClosedSkeleton12 w681_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_4 : List Int := [-1,6,-1,6,-1,-6,-1,6,1,1,-6,-6]
private theorem k681_4 : ClosedSkeleton12 w681_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_5 : List Int := [1,-6,-1,-6,1,-6,-1,6,1,1,-6,-6]
private theorem k681_5 : ClosedSkeleton12 w681_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w681_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w681_5 28 (by decide +kernel))
private def w681_6 : List Int := [1,-6,1,-6,1,-6,-1,6,1,1,-6,-6]
private theorem k681_6 : ClosedSkeleton12 w681_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_7 : List Int := [6,-1,-1,-6,-6,-6,-1,6,1,1,-6,-6]
private theorem k681_7 : ClosedSkeleton12 w681_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w681_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w681_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w681_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_7 28 (by decide +kernel))
private def w681_8 : List Int := [-1,6,-1,-6,-1,6,-1,6,1,1,-6,-6]
private theorem k681_8 : ClosedSkeleton12 w681_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_9 : List Int := [1,6,-1,6,-1,6,-1,6,1,1,-6,-6]
private theorem k681_9 : ClosedSkeleton12 w681_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_10 : List Int := [-1,-6,-1,-6,1,6,-1,6,1,1,-6,-6]
private theorem k681_10 : ClosedSkeleton12 w681_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_11 : List Int := [-6,1,6,6,1,6,-1,6,1,1,-6,-6]
private theorem k681_11 : ClosedSkeleton12 w681_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w681_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w681_11 28 (by decide +kernel))
private def w681_12 : List Int := [1,-6,-6,1,6,6,-1,6,1,1,-6,-6]
private theorem k681_12 : ClosedSkeleton12 w681_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w681_13 : List Int := [6,-1,-1,6,6,6,-1,6,1,1,-6,-6]
private theorem k681_13 : ClosedSkeleton12 w681_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket681 : List (List Int) := [w681_0,w681_1,w681_2,w681_3,w681_4,w681_5,w681_6,w681_7,w681_8,w681_9,w681_10,w681_11,w681_12,w681_13]
private theorem cov681 : dfaShardWords suffix681 6 = bucket681 := by decide +kernel
theorem close681 (v : List Int) (hv : v ∈ dfaShardWords suffix681 6) : ClosedSkeleton12 v := by
  rw [cov681] at hv
  simp only [bucket681,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k681_0
  · exact hv.symm ▸ k681_1
  · exact hv.symm ▸ k681_2
  · exact hv.symm ▸ k681_3
  · exact hv.symm ▸ k681_4
  · exact hv.symm ▸ k681_5
  · exact hv.symm ▸ k681_6
  · exact hv.symm ▸ k681_7
  · exact hv.symm ▸ k681_8
  · exact hv.symm ▸ k681_9
  · exact hv.symm ▸ k681_10
  · exact hv.symm ▸ k681_11
  · exact hv.symm ▸ k681_12
  · exact hv.symm ▸ k681_13
#print axioms close681
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix682 : List Int := [1,6,1,1,-6,-6]
private def w682_0 : List Int := [6,6,6,6,1,1,1,6,1,1,-6,-6]
private theorem k682_0 : ClosedSkeleton12 w682_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_1 : List Int := [1,6,-1,-1,-6,1,1,6,1,1,-6,-6]
private theorem k682_1 : ClosedSkeleton12 w682_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_2 : List Int := [-6,1,-6,1,6,1,1,6,1,1,-6,-6]
private theorem k682_2 : ClosedSkeleton12 w682_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_3 : List Int := [6,-1,-1,-1,-1,-6,1,6,1,1,-6,-6]
private theorem k682_3 : ClosedSkeleton12 w682_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w682_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_3 28 (by decide +kernel))
private def w682_4 : List Int := [-1,-6,1,-6,-1,-6,1,6,1,1,-6,-6]
private theorem k682_4 : ClosedSkeleton12 w682_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w682_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_4 28 (by decide +kernel))
private def w682_5 : List Int := [1,6,1,-6,1,-6,1,6,1,1,-6,-6]
private theorem k682_5 : ClosedSkeleton12 w682_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_6 : List Int := [-6,-6,1,1,-6,-6,1,6,1,1,-6,-6]
private theorem k682_6 : ClosedSkeleton12 w682_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_7 : List Int := [6,1,1,-6,-6,-6,1,6,1,1,-6,-6]
private theorem k682_7 : ClosedSkeleton12 w682_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_8 : List Int := [6,-1,-1,-1,-1,6,1,6,1,1,-6,-6]
private theorem k682_8 : ClosedSkeleton12 w682_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w682_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_8 28 (by decide +kernel))
private def w682_9 : List Int := [-1,-6,1,-6,-1,6,1,6,1,1,-6,-6]
private theorem k682_9 : ClosedSkeleton12 w682_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_10 : List Int := [1,6,1,-6,1,6,1,6,1,1,-6,-6]
private theorem k682_10 : ClosedSkeleton12 w682_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w682_11 : List Int := [-6,-6,1,1,6,6,1,6,1,1,-6,-6]
private theorem k682_11 : ClosedSkeleton12 w682_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_11 28 (by decide +kernel))
private def w682_12 : List Int := [6,1,1,6,6,6,1,6,1,1,-6,-6]
private theorem k682_12 : ClosedSkeleton12 w682_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w682_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w682_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w682_12 28 (by decide +kernel))
def bucket682 : List (List Int) := [w682_0,w682_1,w682_2,w682_3,w682_4,w682_5,w682_6,w682_7,w682_8,w682_9,w682_10,w682_11,w682_12]
private theorem cov682 : dfaShardWords suffix682 6 = bucket682 := by decide +kernel
theorem close682 (v : List Int) (hv : v ∈ dfaShardWords suffix682 6) : ClosedSkeleton12 v := by
  rw [cov682] at hv
  simp only [bucket682,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k682_0
  · exact hv.symm ▸ k682_1
  · exact hv.symm ▸ k682_2
  · exact hv.symm ▸ k682_3
  · exact hv.symm ▸ k682_4
  · exact hv.symm ▸ k682_5
  · exact hv.symm ▸ k682_6
  · exact hv.symm ▸ k682_7
  · exact hv.symm ▸ k682_8
  · exact hv.symm ▸ k682_9
  · exact hv.symm ▸ k682_10
  · exact hv.symm ▸ k682_11
  · exact hv.symm ▸ k682_12
#print axioms close682
end AK3.Cost13.Batch
