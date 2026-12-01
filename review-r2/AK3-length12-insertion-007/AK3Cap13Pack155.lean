import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix623 : List Int := [6,-1,-1,6,1,-6]
private def w623_0 : List Int := [-1,-1,-6,-6,-1,-1,6,-1,-1,6,1,-6]
private theorem k623_0 : ClosedSkeleton12 w623_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_0 28 (by decide +kernel))
private def w623_1 : List Int := [-6,1,-6,-1,-6,-1,6,-1,-1,6,1,-6]
private theorem k623_1 : ClosedSkeleton12 w623_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_2 : List Int := [6,1,-6,1,-6,-1,6,-1,-1,6,1,-6]
private theorem k623_2 : ClosedSkeleton12 w623_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_3 : List Int := [-6,-1,-6,-1,6,-1,6,-1,-1,6,1,-6]
private theorem k623_3 : ClosedSkeleton12 w623_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_4 : List Int := [-1,6,1,1,6,-1,6,-1,-1,6,1,-6]
private theorem k623_4 : ClosedSkeleton12 w623_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_5 : List Int := [1,-6,-1,-1,-6,1,6,-1,-1,6,1,-6]
private theorem k623_5 : ClosedSkeleton12 w623_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_6 : List Int := [1,-6,1,1,-6,1,6,-1,-1,6,1,-6]
private theorem k623_6 : ClosedSkeleton12 w623_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w623_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_6 28 (by decide +kernel))
private def w623_7 : List Int := [-6,-1,6,-1,6,1,6,-1,-1,6,1,-6]
private theorem k623_7 : ClosedSkeleton12 w623_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_8 : List Int := [1,6,6,6,6,1,6,-1,-1,6,1,-6]
private theorem k623_8 : ClosedSkeleton12 w623_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w623_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_8 28 (by decide +kernel))
private def w623_9 : List Int := [6,-1,-6,-6,-1,6,6,-1,-1,6,1,-6]
private theorem k623_9 : ClosedSkeleton12 w623_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_10 : List Int := [6,-1,6,6,-1,6,6,-1,-1,6,1,-6]
private theorem k623_10 : ClosedSkeleton12 w623_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w623_11 : List Int := [6,1,1,1,1,6,6,-1,-1,6,1,-6]
private theorem k623_11 : ClosedSkeleton12 w623_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w623_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w623_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w623_11 28 (by decide +kernel))
private def w623_12 : List Int := [-1,-6,1,-6,1,6,6,-1,-1,6,1,-6]
private theorem k623_12 : ClosedSkeleton12 w623_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket623 : List (List Int) := [w623_0,w623_1,w623_2,w623_3,w623_4,w623_5,w623_6,w623_7,w623_8,w623_9,w623_10,w623_11,w623_12]
private theorem cov623 : dfaShardWords suffix623 6 = bucket623 := by decide +kernel
theorem close623 (v : List Int) (hv : v ∈ dfaShardWords suffix623 6) : ClosedSkeleton12 v := by
  rw [cov623] at hv
  simp only [bucket623,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k623_0
  · exact hv.symm ▸ k623_1
  · exact hv.symm ▸ k623_2
  · exact hv.symm ▸ k623_3
  · exact hv.symm ▸ k623_4
  · exact hv.symm ▸ k623_5
  · exact hv.symm ▸ k623_6
  · exact hv.symm ▸ k623_7
  · exact hv.symm ▸ k623_8
  · exact hv.symm ▸ k623_9
  · exact hv.symm ▸ k623_10
  · exact hv.symm ▸ k623_11
  · exact hv.symm ▸ k623_12
#print axioms close623
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix624 : List Int := [-1,-6,-1,6,1,-6]
private def w624_0 : List Int := [6,-1,-1,-1,6,-1,-1,-6,-1,6,1,-6]
private theorem k624_0 : ClosedSkeleton12 w624_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w624_1 : List Int := [6,1,1,1,6,-1,-1,-6,-1,6,1,-6]
private theorem k624_1 : ClosedSkeleton12 w624_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w624_2 : List Int := [1,1,1,1,1,-6,-1,-6,-1,6,1,-6]
private theorem k624_2 : ClosedSkeleton12 w624_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w624_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w624_2 28 (by decide +kernel))
private def w624_3 : List Int := [6,6,-1,-6,-6,-6,-1,-6,-1,6,1,-6]
private theorem k624_3 : ClosedSkeleton12 w624_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w624_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w624_3 28 (by decide +kernel))
private def w624_4 : List Int := [6,6,-1,6,6,6,-1,-6,-1,6,1,-6]
private theorem k624_4 : ClosedSkeleton12 w624_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w624_5 : List Int := [-1,6,6,6,6,6,-1,-6,-1,6,1,-6]
private theorem k624_5 : ClosedSkeleton12 w624_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket624 : List (List Int) := [w624_0,w624_1,w624_2,w624_3,w624_4,w624_5]
private theorem cov624 : dfaShardWords suffix624 6 = bucket624 := by decide +kernel
theorem close624 (v : List Int) (hv : v ∈ dfaShardWords suffix624 6) : ClosedSkeleton12 v := by
  rw [cov624] at hv
  simp only [bucket624,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k624_0
  · exact hv.symm ▸ k624_1
  · exact hv.symm ▸ k624_2
  · exact hv.symm ▸ k624_3
  · exact hv.symm ▸ k624_4
  · exact hv.symm ▸ k624_5
#print axioms close624
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix625 : List Int := [1,-6,-1,6,1,-6]
private def w625_0 : List Int := [-1,-6,1,1,1,1,1,-6,-1,6,1,-6]
private theorem k625_0 : ClosedSkeleton12 w625_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_1 : List Int := [-6,-6,-6,-1,-6,1,1,-6,-1,6,1,-6]
private theorem k625_1 : ClosedSkeleton12 w625_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_2 : List Int := [6,6,6,-1,-6,1,1,-6,-1,6,1,-6]
private theorem k625_2 : ClosedSkeleton12 w625_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_3 : List Int := [-6,-1,-6,-6,-6,1,1,-6,-1,6,1,-6]
private theorem k625_3 : ClosedSkeleton12 w625_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_4 : List Int := [-6,-1,6,6,6,1,1,-6,-1,6,1,-6]
private theorem k625_4 : ClosedSkeleton12 w625_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_5 : List Int := [-6,1,1,6,1,-6,1,-6,-1,6,1,-6]
private theorem k625_5 : ClosedSkeleton12 w625_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_6 : List Int := [6,-1,-6,1,-6,-6,1,-6,-1,6,1,-6]
private theorem k625_6 : ClosedSkeleton12 w625_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_6 28 (by decide +kernel))
private def w625_7 : List Int := [6,-1,6,1,-6,-6,1,-6,-1,6,1,-6]
private theorem k625_7 : ClosedSkeleton12 w625_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_8 : List Int := [-6,-6,-1,-1,-1,6,1,-6,-1,6,1,-6]
private theorem k625_8 : ClosedSkeleton12 w625_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_9 : List Int := [-6,-6,1,1,1,6,1,-6,-1,6,1,-6]
private theorem k625_9 : ClosedSkeleton12 w625_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_10 : List Int := [6,1,1,-6,1,6,1,-6,-1,6,1,-6]
private theorem k625_10 : ClosedSkeleton12 w625_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w625_11 : List Int := [6,1,1,6,1,6,1,-6,-1,6,1,-6]
private theorem k625_11 : ClosedSkeleton12 w625_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w625_11 28 (by decide +kernel))
private def w625_12 : List Int := [-6,-1,6,1,6,6,1,-6,-1,6,1,-6]
private theorem k625_12 : ClosedSkeleton12 w625_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w625_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w625_12 16 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    right; left
    change testPairs (readPairs w625_12 22 gates3 roots3) links3 = false
    have hp : readPairs w625_12 22 gates3 roots3 = [(code 59,code 5),(code 49,code 48),(code 53,code 27),(code 37,code 47),(code 22,code 16),(code 52,code 54),(code 11,code 51),(code 9,code 34),(code 47,code 12),(code 6,code 8),(code 5,code 42),(code 10,code 21),(code 41,code 22),(code 29,code 26),(code 8,code 3),(code 28,code 53),(code 51,code 18),(code 2,code 17)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w625_12 28 (by decide +kernel))
def bucket625 : List (List Int) := [w625_0,w625_1,w625_2,w625_3,w625_4,w625_5,w625_6,w625_7,w625_8,w625_9,w625_10,w625_11,w625_12]
private theorem cov625 : dfaShardWords suffix625 6 = bucket625 := by decide +kernel
theorem close625 (v : List Int) (hv : v ∈ dfaShardWords suffix625 6) : ClosedSkeleton12 v := by
  rw [cov625] at hv
  simp only [bucket625,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k625_0
  · exact hv.symm ▸ k625_1
  · exact hv.symm ▸ k625_2
  · exact hv.symm ▸ k625_3
  · exact hv.symm ▸ k625_4
  · exact hv.symm ▸ k625_5
  · exact hv.symm ▸ k625_6
  · exact hv.symm ▸ k625_7
  · exact hv.symm ▸ k625_8
  · exact hv.symm ▸ k625_9
  · exact hv.symm ▸ k625_10
  · exact hv.symm ▸ k625_11
  · exact hv.symm ▸ k625_12
#print axioms close625
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix626 : List Int := [-6,-6,-1,6,1,-6]
private def w626_0 : List Int := [-6,1,-6,-6,-1,-1,-6,-6,-1,6,1,-6]
private theorem k626_0 : ClosedSkeleton12 w626_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_1 : List Int := [-1,-6,-1,6,-1,-1,-6,-6,-1,6,1,-6]
private theorem k626_1 : ClosedSkeleton12 w626_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_2 : List Int := [-6,-1,-1,-6,-6,-1,-6,-6,-1,6,1,-6]
private theorem k626_2 : ClosedSkeleton12 w626_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_3 : List Int := [6,6,-1,-1,6,-1,-6,-6,-1,6,1,-6]
private theorem k626_3 : ClosedSkeleton12 w626_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_4 : List Int := [-1,6,6,-1,6,-1,-6,-6,-1,6,1,-6]
private theorem k626_4 : ClosedSkeleton12 w626_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_5 : List Int := [-6,1,-6,-6,1,1,-6,-6,-1,6,1,-6]
private theorem k626_5 : ClosedSkeleton12 w626_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_6 : List Int := [-1,-6,-1,6,1,1,-6,-6,-1,6,1,-6]
private theorem k626_6 : ClosedSkeleton12 w626_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_7 : List Int := [-6,-1,-1,-6,-6,1,-6,-6,-1,6,1,-6]
private theorem k626_7 : ClosedSkeleton12 w626_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_8 : List Int := [6,6,-1,-1,6,1,-6,-6,-1,6,1,-6]
private theorem k626_8 : ClosedSkeleton12 w626_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_9 : List Int := [-1,6,6,-1,6,1,-6,-6,-1,6,1,-6]
private theorem k626_9 : ClosedSkeleton12 w626_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_10 : List Int := [-6,-6,1,-6,-1,-6,-6,-6,-1,6,1,-6]
private theorem k626_10 : ClosedSkeleton12 w626_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w626_11 : List Int := [6,1,-6,1,1,-6,-6,-6,-1,6,1,-6]
private theorem k626_11 : ClosedSkeleton12 w626_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w626_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w626_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w626_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w626_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w626_11 28 (by decide +kernel))
private def w626_12 : List Int := [1,1,-6,-1,-6,-6,-6,-6,-1,6,1,-6]
private theorem k626_12 : ClosedSkeleton12 w626_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket626 : List (List Int) := [w626_0,w626_1,w626_2,w626_3,w626_4,w626_5,w626_6,w626_7,w626_8,w626_9,w626_10,w626_11,w626_12]
private theorem cov626 : dfaShardWords suffix626 6 = bucket626 := by decide +kernel
theorem close626 (v : List Int) (hv : v ∈ dfaShardWords suffix626 6) : ClosedSkeleton12 v := by
  rw [cov626] at hv
  simp only [bucket626,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k626_0
  · exact hv.symm ▸ k626_1
  · exact hv.symm ▸ k626_2
  · exact hv.symm ▸ k626_3
  · exact hv.symm ▸ k626_4
  · exact hv.symm ▸ k626_5
  · exact hv.symm ▸ k626_6
  · exact hv.symm ▸ k626_7
  · exact hv.symm ▸ k626_8
  · exact hv.symm ▸ k626_9
  · exact hv.symm ▸ k626_10
  · exact hv.symm ▸ k626_11
  · exact hv.symm ▸ k626_12
#print axioms close626
end AK3.Cost13.Batch
