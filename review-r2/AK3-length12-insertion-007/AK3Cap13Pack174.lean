import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix700 : List Int := [1,6,6,1,-6,-6]
private def w700_0 : List Int := [-6,1,6,1,1,1,1,6,6,1,-6,-6]
private theorem k700_0 : ClosedSkeleton12 w700_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_1 : List Int := [6,6,1,6,1,1,1,6,6,1,-6,-6]
private theorem k700_1 : ClosedSkeleton12 w700_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_2 : List Int := [-1,-6,-1,-6,-6,1,1,6,6,1,-6,-6]
private theorem k700_2 : ClosedSkeleton12 w700_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_3 : List Int := [1,1,-6,-1,6,1,1,6,6,1,-6,-6]
private theorem k700_3 : ClosedSkeleton12 w700_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w700_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w700_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w700_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w700_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w700_3 28 (by decide +kernel))
private def w700_4 : List Int := [6,-1,-1,-6,-1,-6,1,6,6,1,-6,-6]
private theorem k700_4 : ClosedSkeleton12 w700_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_5 : List Int := [-1,-6,1,1,-6,-6,1,6,6,1,-6,-6]
private theorem k700_5 : ClosedSkeleton12 w700_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_6 : List Int := [1,1,6,6,-1,6,1,6,6,1,-6,-6]
private theorem k700_6 : ClosedSkeleton12 w700_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w700_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w700_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w700_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w700_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w700_6 28 (by decide +kernel))
private def w700_7 : List Int := [-1,6,6,1,1,6,1,6,6,1,-6,-6]
private theorem k700_7 : ClosedSkeleton12 w700_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_8 : List Int := [-6,-6,-6,-6,1,6,1,6,6,1,-6,-6]
private theorem k700_8 : ClosedSkeleton12 w700_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w700_9 : List Int := [6,1,-6,-1,6,6,1,6,6,1,-6,-6]
private theorem k700_9 : ClosedSkeleton12 w700_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket700 : List (List Int) := [w700_0,w700_1,w700_2,w700_3,w700_4,w700_5,w700_6,w700_7,w700_8,w700_9]
private theorem cov700 : dfaShardWords suffix700 6 = bucket700 := by decide +kernel
theorem close700 (v : List Int) (hv : v ∈ dfaShardWords suffix700 6) : ClosedSkeleton12 v := by
  rw [cov700] at hv
  simp only [bucket700,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k700_0
  · exact hv.symm ▸ k700_1
  · exact hv.symm ▸ k700_2
  · exact hv.symm ▸ k700_3
  · exact hv.symm ▸ k700_4
  · exact hv.symm ▸ k700_5
  · exact hv.symm ▸ k700_6
  · exact hv.symm ▸ k700_7
  · exact hv.symm ▸ k700_8
  · exact hv.symm ▸ k700_9
#print axioms close700
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix701 : List Int := [6,6,6,1,-6,-6]
private def w701_0 : List Int := [-6,-1,-1,-1,-1,-1,6,6,6,1,-6,-6]
private theorem k701_0 : ClosedSkeleton12 w701_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w701_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w701_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w701_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w701_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w701_0 28 (by decide +kernel))
private def w701_1 : List Int := [-1,-1,-1,-1,-6,-1,6,6,6,1,-6,-6]
private theorem k701_1 : ClosedSkeleton12 w701_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w701_2 : List Int := [6,6,6,6,6,1,6,6,6,1,-6,-6]
private theorem k701_2 : ClosedSkeleton12 w701_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w701_3 : List Int := [-6,-6,1,-6,-1,6,6,6,6,1,-6,-6]
private theorem k701_3 : ClosedSkeleton12 w701_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w701_4 : List Int := [6,1,-6,1,1,6,6,6,6,1,-6,-6]
private theorem k701_4 : ClosedSkeleton12 w701_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w701_5 : List Int := [-1,-6,-1,6,6,6,6,6,6,1,-6,-6]
private theorem k701_5 : ClosedSkeleton12 w701_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket701 : List (List Int) := [w701_0,w701_1,w701_2,w701_3,w701_4,w701_5]
private theorem cov701 : dfaShardWords suffix701 6 = bucket701 := by decide +kernel
theorem close701 (v : List Int) (hv : v ∈ dfaShardWords suffix701 6) : ClosedSkeleton12 v := by
  rw [cov701] at hv
  simp only [bucket701,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k701_0
  · exact hv.symm ▸ k701_1
  · exact hv.symm ▸ k701_2
  · exact hv.symm ▸ k701_3
  · exact hv.symm ▸ k701_4
  · exact hv.symm ▸ k701_5
#print axioms close701
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix702 : List Int := [-1,-1,-1,-6,-6,-6]
private def w702_0 : List Int := [6,-1,-6,1,-6,-1,-1,-1,-1,-6,-6,-6]
private theorem k702_0 : ClosedSkeleton12 w702_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_1 : List Int := [6,-1,6,1,-6,-1,-1,-1,-1,-6,-6,-6]
private theorem k702_1 : ClosedSkeleton12 w702_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_2 : List Int := [-1,-6,-1,-1,6,-1,-1,-1,-1,-6,-6,-6]
private theorem k702_2 : ClosedSkeleton12 w702_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_3 : List Int := [-1,6,1,-6,-1,-6,-1,-1,-1,-6,-6,-6]
private theorem k702_3 : ClosedSkeleton12 w702_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_4 : List Int := [-1,6,1,6,-1,-6,-1,-1,-1,-6,-6,-6]
private theorem k702_4 : ClosedSkeleton12 w702_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_5 : List Int := [1,6,-1,-6,1,-6,-1,-1,-1,-6,-6,-6]
private theorem k702_5 : ClosedSkeleton12 w702_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_6 : List Int := [6,6,1,1,-6,-6,-1,-1,-1,-6,-6,-6]
private theorem k702_6 : ClosedSkeleton12 w702_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w702_7 : List Int := [-6,-1,-1,-1,-1,6,-1,-1,-1,-6,-6,-6]
private theorem k702_7 : ClosedSkeleton12 w702_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w702_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w702_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w702_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w702_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w702_7 28 (by decide +kernel))
def bucket702 : List (List Int) := [w702_0,w702_1,w702_2,w702_3,w702_4,w702_5,w702_6,w702_7]
private theorem cov702 : dfaShardWords suffix702 6 = bucket702 := by decide +kernel
theorem close702 (v : List Int) (hv : v ∈ dfaShardWords suffix702 6) : ClosedSkeleton12 v := by
  rw [cov702] at hv
  simp only [bucket702,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k702_0
  · exact hv.symm ▸ k702_1
  · exact hv.symm ▸ k702_2
  · exact hv.symm ▸ k702_3
  · exact hv.symm ▸ k702_4
  · exact hv.symm ▸ k702_5
  · exact hv.symm ▸ k702_6
  · exact hv.symm ▸ k702_7
#print axioms close702
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix703 : List Int := [-6,-1,-1,-6,-6,-6]
private def w703_0 : List Int := [-6,-6,1,6,1,1,-6,-1,-1,-6,-6,-6]
private theorem k703_0 : ClosedSkeleton12 w703_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_1 : List Int := [-1,6,-1,-6,-6,1,-6,-1,-1,-6,-6,-6]
private theorem k703_1 : ClosedSkeleton12 w703_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_2 : List Int := [1,1,6,-1,6,1,-6,-1,-1,-6,-6,-6]
private theorem k703_2 : ClosedSkeleton12 w703_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_3 : List Int := [1,6,6,-1,-1,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_3 : ClosedSkeleton12 w703_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w703_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w703_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w703_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w703_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w703_3 28 (by decide +kernel))
private def w703_4 : List Int := [-1,-1,6,6,-1,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_4 : ClosedSkeleton12 w703_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_5 : List Int := [1,6,6,1,1,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_5 : ClosedSkeleton12 w703_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w703_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w703_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w703_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w703_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w703_5 28 (by decide +kernel))
private def w703_6 : List Int := [-1,-1,6,6,1,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_6 : ClosedSkeleton12 w703_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_7 : List Int := [-6,-1,6,-1,-6,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_7 : ClosedSkeleton12 w703_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w703_8 : List Int := [1,-6,-6,-6,-6,-6,-6,-1,-1,-6,-6,-6]
private theorem k703_8 : ClosedSkeleton12 w703_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket703 : List (List Int) := [w703_0,w703_1,w703_2,w703_3,w703_4,w703_5,w703_6,w703_7,w703_8]
private theorem cov703 : dfaShardWords suffix703 6 = bucket703 := by decide +kernel
theorem close703 (v : List Int) (hv : v ∈ dfaShardWords suffix703 6) : ClosedSkeleton12 v := by
  rw [cov703] at hv
  simp only [bucket703,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k703_0
  · exact hv.symm ▸ k703_1
  · exact hv.symm ▸ k703_2
  · exact hv.symm ▸ k703_3
  · exact hv.symm ▸ k703_4
  · exact hv.symm ▸ k703_5
  · exact hv.symm ▸ k703_6
  · exact hv.symm ▸ k703_7
  · exact hv.symm ▸ k703_8
#print axioms close703
end AK3.Cost13.Batch
