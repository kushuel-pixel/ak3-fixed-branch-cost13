import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix659 : List Int := [6,-1,-6,-1,-6,-6]
private def w659_0 : List Int := [1,6,6,-1,-1,-1,6,-1,-6,-1,-6,-6]
private theorem k659_0 : ClosedSkeleton12 w659_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_1 : List Int := [-1,-1,6,6,-1,-1,6,-1,-6,-1,-6,-6]
private theorem k659_1 : ClosedSkeleton12 w659_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w659_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w659_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w659_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w659_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w659_1 28 gates3 roots3) links3 (by decide +kernel)))
private def w659_2 : List Int := [-6,-1,6,-1,-6,-1,6,-1,-6,-1,-6,-6]
private theorem k659_2 : ClosedSkeleton12 w659_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_3 : List Int := [1,-6,-6,-6,-6,-1,6,-1,-6,-1,-6,-6]
private theorem k659_3 : ClosedSkeleton12 w659_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_4 : List Int := [6,1,6,-1,6,-1,6,-1,-6,-1,-6,-6]
private theorem k659_4 : ClosedSkeleton12 w659_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w659_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w659_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w659_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w659_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w659_4 28 (by decide +kernel))
private def w659_5 : List Int := [1,6,6,1,1,1,6,-1,-6,-1,-6,-6]
private theorem k659_5 : ClosedSkeleton12 w659_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_6 : List Int := [-1,-1,6,6,1,1,6,-1,-6,-1,-6,-6]
private theorem k659_6 : ClosedSkeleton12 w659_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_7 : List Int := [-6,-1,6,-1,-6,1,6,-1,-6,-1,-6,-6]
private theorem k659_7 : ClosedSkeleton12 w659_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_8 : List Int := [1,-6,-6,-6,-6,1,6,-1,-6,-1,-6,-6]
private theorem k659_8 : ClosedSkeleton12 w659_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_9 : List Int := [6,1,6,-1,6,1,6,-1,-6,-1,-6,-6]
private theorem k659_9 : ClosedSkeleton12 w659_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_10 : List Int := [6,1,-6,-6,-1,6,6,-1,-6,-1,-6,-6]
private theorem k659_10 : ClosedSkeleton12 w659_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_11 : List Int := [-1,6,-1,6,1,6,6,-1,-6,-1,-6,-6]
private theorem k659_11 : ClosedSkeleton12 w659_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w659_12 : List Int := [1,1,1,1,6,6,6,-1,-6,-1,-6,-6]
private theorem k659_12 : ClosedSkeleton12 w659_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket659 : List (List Int) := [w659_0,w659_1,w659_2,w659_3,w659_4,w659_5,w659_6,w659_7,w659_8,w659_9,w659_10,w659_11,w659_12]
private theorem cov659 : dfaShardWords suffix659 6 = bucket659 := by decide +kernel
theorem close659 (v : List Int) (hv : v ∈ dfaShardWords suffix659 6) : ClosedSkeleton12 v := by
  rw [cov659] at hv
  simp only [bucket659,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k659_0
  · exact hv.symm ▸ k659_1
  · exact hv.symm ▸ k659_2
  · exact hv.symm ▸ k659_3
  · exact hv.symm ▸ k659_4
  · exact hv.symm ▸ k659_5
  · exact hv.symm ▸ k659_6
  · exact hv.symm ▸ k659_7
  · exact hv.symm ▸ k659_8
  · exact hv.symm ▸ k659_9
  · exact hv.symm ▸ k659_10
  · exact hv.symm ▸ k659_11
  · exact hv.symm ▸ k659_12
#print axioms close659
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix660 : List Int := [1,1,-6,-1,-6,-6]
private def w660_0 : List Int := [-6,-1,-6,-6,1,1,1,1,-6,-1,-6,-6]
private theorem k660_0 : ClosedSkeleton12 w660_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_1 : List Int := [-1,6,6,1,6,1,1,1,-6,-1,-6,-6]
private theorem k660_1 : ClosedSkeleton12 w660_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_2 : List Int := [1,6,-1,-1,-1,-6,1,1,-6,-1,-6,-6]
private theorem k660_2 : ClosedSkeleton12 w660_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w660_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w660_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w660_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_2 28 (by decide +kernel))
private def w660_3 : List Int := [-6,-6,1,6,-1,-6,1,1,-6,-1,-6,-6]
private theorem k660_3 : ClosedSkeleton12 w660_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w660_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w660_3 28 (by decide +kernel))
private def w660_4 : List Int := [1,6,1,1,1,-6,1,1,-6,-1,-6,-6]
private theorem k660_4 : ClosedSkeleton12 w660_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_5 : List Int := [6,1,6,1,1,-6,1,1,-6,-1,-6,-6]
private theorem k660_5 : ClosedSkeleton12 w660_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_6 : List Int := [-1,-1,-6,-1,-6,-6,1,1,-6,-1,-6,-6]
private theorem k660_6 : ClosedSkeleton12 w660_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_7 : List Int := [-1,-1,-6,1,-6,-6,1,1,-6,-1,-6,-6]
private theorem k660_7 : ClosedSkeleton12 w660_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_8 : List Int := [1,-6,-1,-1,-1,6,1,1,-6,-1,-6,-6]
private theorem k660_8 : ClosedSkeleton12 w660_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w660_9 : List Int := [1,-6,1,1,1,6,1,1,-6,-1,-6,-6]
private theorem k660_9 : ClosedSkeleton12 w660_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket660 : List (List Int) := [w660_0,w660_1,w660_2,w660_3,w660_4,w660_5,w660_6,w660_7,w660_8,w660_9]
private theorem cov660 : dfaShardWords suffix660 6 = bucket660 := by decide +kernel
theorem close660 (v : List Int) (hv : v ∈ dfaShardWords suffix660 6) : ClosedSkeleton12 v := by
  rw [cov660] at hv
  simp only [bucket660,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k660_0
  · exact hv.symm ▸ k660_1
  · exact hv.symm ▸ k660_2
  · exact hv.symm ▸ k660_3
  · exact hv.symm ▸ k660_4
  · exact hv.symm ▸ k660_5
  · exact hv.symm ▸ k660_6
  · exact hv.symm ▸ k660_7
  · exact hv.symm ▸ k660_8
  · exact hv.symm ▸ k660_9
#print axioms close660
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix661 : List Int := [-6,1,-6,-1,-6,-6]
private def w661_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,1,-6,-1,-6,-6]
private theorem k661_0 : ClosedSkeleton12 w661_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_1 : List Int := [-1,6,-1,-1,-6,-1,-6,1,-6,-1,-6,-6]
private theorem k661_1 : ClosedSkeleton12 w661_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_2 : List Int := [-6,-1,-6,1,-6,-1,-6,1,-6,-1,-6,-6]
private theorem k661_2 : ClosedSkeleton12 w661_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_3 : List Int := [-1,6,-1,-1,6,-1,-6,1,-6,-1,-6,-6]
private theorem k661_3 : ClosedSkeleton12 w661_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w661_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_3 28 (by decide +kernel))
private def w661_4 : List Int := [-6,-1,-6,1,6,-1,-6,1,-6,-1,-6,-6]
private theorem k661_4 : ClosedSkeleton12 w661_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_5 : List Int := [-1,-6,-6,1,1,1,-6,1,-6,-1,-6,-6]
private theorem k661_5 : ClosedSkeleton12 w661_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_6 : List Int := [1,6,1,1,-6,1,-6,1,-6,-1,-6,-6]
private theorem k661_6 : ClosedSkeleton12 w661_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w661_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_6 28 (by decide +kernel))
private def w661_7 : List Int := [6,1,6,1,-6,1,-6,1,-6,-1,-6,-6]
private theorem k661_7 : ClosedSkeleton12 w661_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_8 : List Int := [-6,1,-6,-1,6,1,-6,1,-6,-1,-6,-6]
private theorem k661_8 : ClosedSkeleton12 w661_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w661_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_8 28 (by decide +kernel))
private def w661_9 : List Int := [6,1,-6,1,6,1,-6,1,-6,-1,-6,-6]
private theorem k661_9 : ClosedSkeleton12 w661_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,1,-6,-1,-6,-6]
private theorem k661_10 : ClosedSkeleton12 w661_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w661_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,1,-6,-1,-6,-6]
private theorem k661_11 : ClosedSkeleton12 w661_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w661_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w661_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w661_11 28 (by decide +kernel))
def bucket661 : List (List Int) := [w661_0,w661_1,w661_2,w661_3,w661_4,w661_5,w661_6,w661_7,w661_8,w661_9,w661_10,w661_11]
private theorem cov661 : dfaShardWords suffix661 6 = bucket661 := by decide +kernel
theorem close661 (v : List Int) (hv : v ∈ dfaShardWords suffix661 6) : ClosedSkeleton12 v := by
  rw [cov661] at hv
  simp only [bucket661,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k661_0
  · exact hv.symm ▸ k661_1
  · exact hv.symm ▸ k661_2
  · exact hv.symm ▸ k661_3
  · exact hv.symm ▸ k661_4
  · exact hv.symm ▸ k661_5
  · exact hv.symm ▸ k661_6
  · exact hv.symm ▸ k661_7
  · exact hv.symm ▸ k661_8
  · exact hv.symm ▸ k661_9
  · exact hv.symm ▸ k661_10
  · exact hv.symm ▸ k661_11
#print axioms close661
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix662 : List Int := [6,1,-6,-1,-6,-6]
private def w662_0 : List Int := [6,6,-1,-1,-1,-1,6,1,-6,-1,-6,-6]
private theorem k662_0 : ClosedSkeleton12 w662_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_1 : List Int := [-1,6,6,-1,-1,-1,6,1,-6,-1,-6,-6]
private theorem k662_1 : ClosedSkeleton12 w662_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_2 : List Int := [-6,-1,6,1,-6,-1,6,1,-6,-1,-6,-6]
private theorem k662_2 : ClosedSkeleton12 w662_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_2 28 (by decide +kernel))
private def w662_3 : List Int := [6,-1,-6,1,6,-1,6,1,-6,-1,-6,-6]
private theorem k662_3 : ClosedSkeleton12 w662_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_4 : List Int := [6,-1,6,1,6,-1,6,1,-6,-1,-6,-6]
private theorem k662_4 : ClosedSkeleton12 w662_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_5 : List Int := [-1,-1,-1,6,6,-1,6,1,-6,-1,-6,-6]
private theorem k662_5 : ClosedSkeleton12 w662_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_5 28 (by decide +kernel))
private def w662_6 : List Int := [1,1,1,6,6,-1,6,1,-6,-1,-6,-6]
private theorem k662_6 : ClosedSkeleton12 w662_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_7 : List Int := [-1,6,6,1,1,1,6,1,-6,-1,-6,-6]
private theorem k662_7 : ClosedSkeleton12 w662_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_8 : List Int := [-6,-6,-6,-6,1,1,6,1,-6,-1,-6,-6]
private theorem k662_8 : ClosedSkeleton12 w662_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_9 : List Int := [-6,1,6,-1,-6,1,6,1,-6,-1,-6,-6]
private theorem k662_9 : ClosedSkeleton12 w662_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_10 : List Int := [-6,1,6,1,-6,1,6,1,-6,-1,-6,-6]
private theorem k662_10 : ClosedSkeleton12 w662_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_11 : List Int := [6,1,-6,-1,6,1,6,1,-6,-1,-6,-6]
private theorem k662_11 : ClosedSkeleton12 w662_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w662_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w662_11 28 (by decide +kernel))
private def w662_12 : List Int := [-1,6,1,-6,-1,6,6,1,-6,-1,-6,-6]
private theorem k662_12 : ClosedSkeleton12 w662_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_13 : List Int := [-1,6,1,6,-1,6,6,1,-6,-1,-6,-6]
private theorem k662_13 : ClosedSkeleton12 w662_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_14 : List Int := [1,6,-1,-6,1,6,6,1,-6,-1,-6,-6]
private theorem k662_14 : ClosedSkeleton12 w662_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_15 : List Int := [-1,-1,-1,-1,6,6,6,1,-6,-1,-6,-6]
private theorem k662_15 : ClosedSkeleton12 w662_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w662_16 : List Int := [-6,1,1,6,6,6,6,1,-6,-1,-6,-6]
private theorem k662_16 : ClosedSkeleton12 w662_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket662 : List (List Int) := [w662_0,w662_1,w662_2,w662_3,w662_4,w662_5,w662_6,w662_7,w662_8,w662_9,w662_10,w662_11,w662_12,w662_13,w662_14,w662_15,w662_16]
private theorem cov662 : dfaShardWords suffix662 6 = bucket662 := by decide +kernel
theorem close662 (v : List Int) (hv : v ∈ dfaShardWords suffix662 6) : ClosedSkeleton12 v := by
  rw [cov662] at hv
  simp only [bucket662,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k662_0
  · exact hv.symm ▸ k662_1
  · exact hv.symm ▸ k662_2
  · exact hv.symm ▸ k662_3
  · exact hv.symm ▸ k662_4
  · exact hv.symm ▸ k662_5
  · exact hv.symm ▸ k662_6
  · exact hv.symm ▸ k662_7
  · exact hv.symm ▸ k662_8
  · exact hv.symm ▸ k662_9
  · exact hv.symm ▸ k662_10
  · exact hv.symm ▸ k662_11
  · exact hv.symm ▸ k662_12
  · exact hv.symm ▸ k662_13
  · exact hv.symm ▸ k662_14
  · exact hv.symm ▸ k662_15
  · exact hv.symm ▸ k662_16
#print axioms close662
end AK3.Cost13.Batch
