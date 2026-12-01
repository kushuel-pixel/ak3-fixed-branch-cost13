import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix619 : List Int := [1,-6,-6,-6,1,-6]
private def w619_0 : List Int := [1,6,-1,-6,1,1,1,-6,-6,-6,1,-6]
private theorem k619_0 : ClosedSkeleton12 w619_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_1 : List Int := [6,6,1,1,-6,1,1,-6,-6,-6,1,-6]
private theorem k619_1 : ClosedSkeleton12 w619_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_2 : List Int := [-1,-1,-1,-1,6,1,1,-6,-6,-6,1,-6]
private theorem k619_2 : ClosedSkeleton12 w619_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_3 : List Int := [-6,1,1,6,6,1,1,-6,-6,-6,1,-6]
private theorem k619_3 : ClosedSkeleton12 w619_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_4 : List Int := [-6,-1,-6,-1,-1,-6,1,-6,-6,-6,1,-6]
private theorem k619_4 : ClosedSkeleton12 w619_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_5 : List Int := [6,6,-1,-6,1,-6,1,-6,-6,-6,1,-6]
private theorem k619_5 : ClosedSkeleton12 w619_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_6 : List Int := [1,1,6,1,-6,-6,1,-6,-6,-6,1,-6]
private theorem k619_6 : ClosedSkeleton12 w619_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_7 : List Int := [-1,6,1,-6,-6,-6,1,-6,-6,-6,1,-6]
private theorem k619_7 : ClosedSkeleton12 w619_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_8 : List Int := [-6,-1,-6,-1,-1,6,1,-6,-6,-6,1,-6]
private theorem k619_8 : ClosedSkeleton12 w619_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_9 : List Int := [6,6,-1,-6,1,6,1,-6,-6,-6,1,-6]
private theorem k619_9 : ClosedSkeleton12 w619_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w619_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w619_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w619_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w619_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w619_9 28 (by decide +kernel))
private def w619_10 : List Int := [1,1,6,1,6,6,1,-6,-6,-6,1,-6]
private theorem k619_10 : ClosedSkeleton12 w619_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w619_11 : List Int := [-1,6,1,6,6,6,1,-6,-6,-6,1,-6]
private theorem k619_11 : ClosedSkeleton12 w619_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket619 : List (List Int) := [w619_0,w619_1,w619_2,w619_3,w619_4,w619_5,w619_6,w619_7,w619_8,w619_9,w619_10,w619_11]
private theorem cov619 : dfaShardWords suffix619 6 = bucket619 := by decide +kernel
theorem close619 (v : List Int) (hv : v ∈ dfaShardWords suffix619 6) : ClosedSkeleton12 v := by
  rw [cov619] at hv
  simp only [bucket619,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k619_0
  · exact hv.symm ▸ k619_1
  · exact hv.symm ▸ k619_2
  · exact hv.symm ▸ k619_3
  · exact hv.symm ▸ k619_4
  · exact hv.symm ▸ k619_5
  · exact hv.symm ▸ k619_6
  · exact hv.symm ▸ k619_7
  · exact hv.symm ▸ k619_8
  · exact hv.symm ▸ k619_9
  · exact hv.symm ▸ k619_10
  · exact hv.symm ▸ k619_11
#print axioms close619
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix620 : List Int := [-6,-6,-6,-6,1,-6]
private def w620_0 : List Int := [6,-1,-1,6,-1,-1,-6,-6,-6,-6,1,-6]
private theorem k620_0 : ClosedSkeleton12 w620_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_1 : List Int := [1,-6,-1,-1,-6,-1,-6,-6,-6,-6,1,-6]
private theorem k620_1 : ClosedSkeleton12 w620_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_2 : List Int := [1,-6,1,1,-6,-1,-6,-6,-6,-6,1,-6]
private theorem k620_2 : ClosedSkeleton12 w620_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_3 : List Int := [-6,-1,6,-1,6,-1,-6,-6,-6,-6,1,-6]
private theorem k620_3 : ClosedSkeleton12 w620_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w620_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_3 28 (by decide +kernel))
private def w620_4 : List Int := [1,6,6,6,6,-1,-6,-6,-6,-6,1,-6]
private theorem k620_4 : ClosedSkeleton12 w620_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_5 : List Int := [-1,-1,-6,-6,1,1,-6,-6,-6,-6,1,-6]
private theorem k620_5 : ClosedSkeleton12 w620_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_6 : List Int := [-6,1,-6,1,-6,1,-6,-6,-6,-6,1,-6]
private theorem k620_6 : ClosedSkeleton12 w620_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w620_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w620_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w620_6 28 (by decide +kernel))
private def w620_7 : List Int := [-6,-6,1,-6,-6,1,-6,-6,-6,-6,1,-6]
private theorem k620_7 : ClosedSkeleton12 w620_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_8 : List Int := [6,-1,-6,-1,6,1,-6,-6,-6,-6,1,-6]
private theorem k620_8 : ClosedSkeleton12 w620_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_9 : List Int := [6,-1,6,-1,6,1,-6,-6,-6,-6,1,-6]
private theorem k620_9 : ClosedSkeleton12 w620_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,-6,-6,-6,1,-6]
private theorem k620_10 : ClosedSkeleton12 w620_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_11 : List Int := [-6,1,6,6,-1,-6,-6,-6,-6,-6,1,-6]
private theorem k620_11 : ClosedSkeleton12 w620_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w620_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w620_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w620_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w620_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w620_11 28 (by decide +kernel))
private def w620_12 : List Int := [1,6,1,6,1,-6,-6,-6,-6,-6,1,-6]
private theorem k620_12 : ClosedSkeleton12 w620_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_13 : List Int := [6,1,6,6,1,-6,-6,-6,-6,-6,1,-6]
private theorem k620_13 : ClosedSkeleton12 w620_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w620_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,-6,-6,-6,1,-6]
private theorem k620_14 : ClosedSkeleton12 w620_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket620 : List (List Int) := [w620_0,w620_1,w620_2,w620_3,w620_4,w620_5,w620_6,w620_7,w620_8,w620_9,w620_10,w620_11,w620_12,w620_13,w620_14]
private theorem cov620 : dfaShardWords suffix620 6 = bucket620 := by decide +kernel
theorem close620 (v : List Int) (hv : v ∈ dfaShardWords suffix620 6) : ClosedSkeleton12 v := by
  rw [cov620] at hv
  simp only [bucket620,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k620_0
  · exact hv.symm ▸ k620_1
  · exact hv.symm ▸ k620_2
  · exact hv.symm ▸ k620_3
  · exact hv.symm ▸ k620_4
  · exact hv.symm ▸ k620_5
  · exact hv.symm ▸ k620_6
  · exact hv.symm ▸ k620_7
  · exact hv.symm ▸ k620_8
  · exact hv.symm ▸ k620_9
  · exact hv.symm ▸ k620_10
  · exact hv.symm ▸ k620_11
  · exact hv.symm ▸ k620_12
  · exact hv.symm ▸ k620_13
  · exact hv.symm ▸ k620_14
#print axioms close620
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix621 : List Int := [-1,-1,-1,6,1,-6]
private def w621_0 : List Int := [1,6,1,6,-1,-1,-1,-1,-1,6,1,-6]
private theorem k621_0 : ClosedSkeleton12 w621_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_1 : List Int := [6,1,6,6,-1,-1,-1,-1,-1,6,1,-6]
private theorem k621_1 : ClosedSkeleton12 w621_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_2 : List Int := [6,6,-1,-1,-6,-1,-1,-1,-1,6,1,-6]
private theorem k621_2 : ClosedSkeleton12 w621_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w621_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w621_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_2 28 (by decide +kernel))
private def w621_3 : List Int := [-1,6,6,-1,-6,-1,-1,-1,-1,6,1,-6]
private theorem k621_3 : ClosedSkeleton12 w621_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_4 : List Int := [-6,-1,-1,6,6,-1,-1,-1,-1,6,1,-6]
private theorem k621_4 : ClosedSkeleton12 w621_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_5 : List Int := [6,6,-1,-6,-1,-6,-1,-1,-1,6,1,-6]
private theorem k621_5 : ClosedSkeleton12 w621_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w621_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w621_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w621_5 28 (by decide +kernel))
private def w621_6 : List Int := [-6,-1,-6,1,1,-6,-1,-1,-1,6,1,-6]
private theorem k621_6 : ClosedSkeleton12 w621_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_7 : List Int := [-1,-1,6,-1,-6,-6,-1,-1,-1,6,1,-6]
private theorem k621_7 : ClosedSkeleton12 w621_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_8 : List Int := [6,1,6,-1,-1,6,-1,-1,-1,6,1,-6]
private theorem k621_8 : ClosedSkeleton12 w621_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_9 : List Int := [-6,-6,1,6,1,6,-1,-1,-1,6,1,-6]
private theorem k621_9 : ClosedSkeleton12 w621_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w621_10 : List Int := [1,1,6,-1,6,6,-1,-1,-1,6,1,-6]
private theorem k621_10 : ClosedSkeleton12 w621_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w621_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w621_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w621_10 28 (by decide +kernel))
def bucket621 : List (List Int) := [w621_0,w621_1,w621_2,w621_3,w621_4,w621_5,w621_6,w621_7,w621_8,w621_9,w621_10]
private theorem cov621 : dfaShardWords suffix621 6 = bucket621 := by decide +kernel
theorem close621 (v : List Int) (hv : v ∈ dfaShardWords suffix621 6) : ClosedSkeleton12 v := by
  rw [cov621] at hv
  simp only [bucket621,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k621_0
  · exact hv.symm ▸ k621_1
  · exact hv.symm ▸ k621_2
  · exact hv.symm ▸ k621_3
  · exact hv.symm ▸ k621_4
  · exact hv.symm ▸ k621_5
  · exact hv.symm ▸ k621_6
  · exact hv.symm ▸ k621_7
  · exact hv.symm ▸ k621_8
  · exact hv.symm ▸ k621_9
  · exact hv.symm ▸ k621_10
#print axioms close621
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix622 : List Int := [-6,-1,-1,6,1,-6]
private def w622_0 : List Int := [6,6,6,6,-1,-1,-6,-1,-1,6,1,-6]
private theorem k622_0 : ClosedSkeleton12 w622_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_1 : List Int := [-6,-6,-1,-6,-6,-1,-6,-1,-1,6,1,-6]
private theorem k622_1 : ClosedSkeleton12 w622_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w622_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_1 28 (by decide +kernel))
private def w622_2 : List Int := [-6,-6,-1,6,6,-1,-6,-1,-1,6,1,-6]
private theorem k622_2 : ClosedSkeleton12 w622_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_3 : List Int := [-6,-6,1,1,1,1,-6,-1,-1,6,1,-6]
private theorem k622_3 : ClosedSkeleton12 w622_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_4 : List Int := [6,1,1,-6,1,1,-6,-1,-1,6,1,-6]
private theorem k622_4 : ClosedSkeleton12 w622_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_5 : List Int := [6,1,1,6,1,1,-6,-1,-1,6,1,-6]
private theorem k622_5 : ClosedSkeleton12 w622_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_6 : List Int := [-1,-6,-1,-1,-6,1,-6,-1,-1,6,1,-6]
private theorem k622_6 : ClosedSkeleton12 w622_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_7 : List Int := [-1,-1,-1,-6,-6,1,-6,-1,-1,6,1,-6]
private theorem k622_7 : ClosedSkeleton12 w622_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_8 : List Int := [1,1,1,-6,-6,1,-6,-1,-1,6,1,-6]
private theorem k622_8 : ClosedSkeleton12 w622_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_9 : List Int := [-6,-1,6,1,6,1,-6,-1,-1,6,1,-6]
private theorem k622_9 : ClosedSkeleton12 w622_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_10 : List Int := [-1,-1,6,-1,-1,-6,-6,-1,-1,6,1,-6]
private theorem k622_10 : ClosedSkeleton12 w622_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_11 : List Int := [-1,6,-1,6,-1,-6,-6,-1,-1,6,1,-6]
private theorem k622_11 : ClosedSkeleton12 w622_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w622_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w622_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w622_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w622_11 28 (by decide +kernel))
private def w622_12 : List Int := [1,-6,-1,-6,1,-6,-6,-1,-1,6,1,-6]
private theorem k622_12 : ClosedSkeleton12 w622_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_13 : List Int := [1,-6,1,-6,1,-6,-6,-1,-1,6,1,-6]
private theorem k622_13 : ClosedSkeleton12 w622_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w622_14 : List Int := [6,-1,-1,-6,-6,-6,-6,-1,-1,6,1,-6]
private theorem k622_14 : ClosedSkeleton12 w622_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket622 : List (List Int) := [w622_0,w622_1,w622_2,w622_3,w622_4,w622_5,w622_6,w622_7,w622_8,w622_9,w622_10,w622_11,w622_12,w622_13,w622_14]
private theorem cov622 : dfaShardWords suffix622 6 = bucket622 := by decide +kernel
theorem close622 (v : List Int) (hv : v ∈ dfaShardWords suffix622 6) : ClosedSkeleton12 v := by
  rw [cov622] at hv
  simp only [bucket622,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k622_0
  · exact hv.symm ▸ k622_1
  · exact hv.symm ▸ k622_2
  · exact hv.symm ▸ k622_3
  · exact hv.symm ▸ k622_4
  · exact hv.symm ▸ k622_5
  · exact hv.symm ▸ k622_6
  · exact hv.symm ▸ k622_7
  · exact hv.symm ▸ k622_8
  · exact hv.symm ▸ k622_9
  · exact hv.symm ▸ k622_10
  · exact hv.symm ▸ k622_11
  · exact hv.symm ▸ k622_12
  · exact hv.symm ▸ k622_13
  · exact hv.symm ▸ k622_14
#print axioms close622
end AK3.Cost13.Batch
