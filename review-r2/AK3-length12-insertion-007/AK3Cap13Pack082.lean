import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix331 : List Int := [1,6,-1,-1,-6,1]
private def w331_0 : List Int := [-1,6,1,1,1,1,1,6,-1,-1,-6,1]
private theorem k331_0 : ClosedSkeleton12 w331_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_1 : List Int := [-6,-6,-6,-1,6,1,1,6,-1,-1,-6,1]
private theorem k331_1 : ClosedSkeleton12 w331_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_2 : List Int := [6,6,6,-1,6,1,1,6,-1,-1,-6,1]
private theorem k331_2 : ClosedSkeleton12 w331_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w331_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w331_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_2 28 (by decide +kernel))
private def w331_3 : List Int := [-1,-6,-6,-1,-1,-6,1,6,-1,-1,-6,1]
private theorem k331_3 : ClosedSkeleton12 w331_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w331_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w331_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w331_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_3 28 (by decide +kernel))
private def w331_4 : List Int := [-6,1,1,-6,1,-6,1,6,-1,-1,-6,1]
private theorem k331_4 : ClosedSkeleton12 w331_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_5 : List Int := [1,1,-6,-6,1,-6,1,6,-1,-1,-6,1]
private theorem k331_5 : ClosedSkeleton12 w331_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w331_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w331_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w331_5 28 (by decide +kernel))
private def w331_6 : List Int := [-1,6,-1,-1,-6,-6,1,6,-1,-1,-6,1]
private theorem k331_6 : ClosedSkeleton12 w331_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_7 : List Int := [-6,-1,-6,1,-6,-6,1,6,-1,-1,-6,1]
private theorem k331_7 : ClosedSkeleton12 w331_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_8 : List Int := [-1,-6,-6,-1,-1,6,1,6,-1,-1,-6,1]
private theorem k331_8 : ClosedSkeleton12 w331_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_9 : List Int := [-6,1,1,-6,1,6,1,6,-1,-1,-6,1]
private theorem k331_9 : ClosedSkeleton12 w331_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_10 : List Int := [1,1,-6,-6,1,6,1,6,-1,-1,-6,1]
private theorem k331_10 : ClosedSkeleton12 w331_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_11 : List Int := [-1,6,-1,-1,6,6,1,6,-1,-1,-6,1]
private theorem k331_11 : ClosedSkeleton12 w331_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w331_12 : List Int := [-6,-1,-6,1,6,6,1,6,-1,-1,-6,1]
private theorem k331_12 : ClosedSkeleton12 w331_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket331 : List (List Int) := [w331_0,w331_1,w331_2,w331_3,w331_4,w331_5,w331_6,w331_7,w331_8,w331_9,w331_10,w331_11,w331_12]
private theorem cov331 : dfaShardWords suffix331 6 = bucket331 := by decide +kernel
theorem close331 (v : List Int) (hv : v ∈ dfaShardWords suffix331 6) : ClosedSkeleton12 v := by
  rw [cov331] at hv
  simp only [bucket331,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k331_0
  · exact hv.symm ▸ k331_1
  · exact hv.symm ▸ k331_2
  · exact hv.symm ▸ k331_3
  · exact hv.symm ▸ k331_4
  · exact hv.symm ▸ k331_5
  · exact hv.symm ▸ k331_6
  · exact hv.symm ▸ k331_7
  · exact hv.symm ▸ k331_8
  · exact hv.symm ▸ k331_9
  · exact hv.symm ▸ k331_10
  · exact hv.symm ▸ k331_11
  · exact hv.symm ▸ k331_12
#print axioms close331
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix332 : List Int := [6,6,-1,-1,-6,1]
private def w332_0 : List Int := [1,6,1,6,-1,-1,6,6,-1,-1,-6,1]
private theorem k332_0 : ClosedSkeleton12 w332_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_1 : List Int := [6,1,6,6,-1,-1,6,6,-1,-1,-6,1]
private theorem k332_1 : ClosedSkeleton12 w332_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_2 : List Int := [6,6,-1,-1,-6,-1,6,6,-1,-1,-6,1]
private theorem k332_2 : ClosedSkeleton12 w332_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_3 : List Int := [-1,6,6,-1,-6,-1,6,6,-1,-1,-6,1]
private theorem k332_3 : ClosedSkeleton12 w332_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_4 : List Int := [-6,-1,-1,6,6,-1,6,6,-1,-1,-6,1]
private theorem k332_4 : ClosedSkeleton12 w332_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_5 : List Int := [-1,-6,-1,-6,1,1,6,6,-1,-1,-6,1]
private theorem k332_5 : ClosedSkeleton12 w332_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_6 : List Int := [-6,1,6,6,1,1,6,6,-1,-1,-6,1]
private theorem k332_6 : ClosedSkeleton12 w332_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_7 : List Int := [-6,-6,-1,-1,-6,1,6,6,-1,-1,-6,1]
private theorem k332_7 : ClosedSkeleton12 w332_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_8 : List Int := [1,-6,-6,1,6,1,6,6,-1,-1,-6,1]
private theorem k332_8 : ClosedSkeleton12 w332_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_9 : List Int := [6,-1,-1,6,6,1,6,6,-1,-1,-6,1]
private theorem k332_9 : ClosedSkeleton12 w332_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w332_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w332_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w332_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w332_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w332_9 28 (by decide +kernel))
private def w332_10 : List Int := [6,1,6,-1,-1,6,6,6,-1,-1,-6,1]
private theorem k332_10 : ClosedSkeleton12 w332_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_11 : List Int := [-6,-6,1,6,1,6,6,6,-1,-1,-6,1]
private theorem k332_11 : ClosedSkeleton12 w332_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w332_12 : List Int := [1,1,6,-1,6,6,6,6,-1,-1,-6,1]
private theorem k332_12 : ClosedSkeleton12 w332_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket332 : List (List Int) := [w332_0,w332_1,w332_2,w332_3,w332_4,w332_5,w332_6,w332_7,w332_8,w332_9,w332_10,w332_11,w332_12]
private theorem cov332 : dfaShardWords suffix332 6 = bucket332 := by decide +kernel
theorem close332 (v : List Int) (hv : v ∈ dfaShardWords suffix332 6) : ClosedSkeleton12 v := by
  rw [cov332] at hv
  simp only [bucket332,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k332_0
  · exact hv.symm ▸ k332_1
  · exact hv.symm ▸ k332_2
  · exact hv.symm ▸ k332_3
  · exact hv.symm ▸ k332_4
  · exact hv.symm ▸ k332_5
  · exact hv.symm ▸ k332_6
  · exact hv.symm ▸ k332_7
  · exact hv.symm ▸ k332_8
  · exact hv.symm ▸ k332_9
  · exact hv.symm ▸ k332_10
  · exact hv.symm ▸ k332_11
  · exact hv.symm ▸ k332_12
#print axioms close332
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix333 : List Int := [-1,-1,-6,-1,-6,1]
private def w333_0 : List Int := [6,-1,-6,-1,-6,-1,-1,-1,-6,-1,-6,1]
private theorem k333_0 : ClosedSkeleton12 w333_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_1 : List Int := [6,-1,6,-1,-6,-1,-1,-1,-6,-1,-6,1]
private theorem k333_1 : ClosedSkeleton12 w333_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_1 28 (by decide +kernel))
private def w333_2 : List Int := [1,6,-1,-1,6,-1,-1,-1,-6,-1,-6,1]
private theorem k333_2 : ClosedSkeleton12 w333_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_2 28 (by decide +kernel))
private def w333_3 : List Int := [-6,-6,1,6,6,-1,-1,-1,-6,-1,-6,1]
private theorem k333_3 : ClosedSkeleton12 w333_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_4 : List Int := [-6,1,1,1,1,-6,-1,-1,-6,-1,-6,1]
private theorem k333_4 : ClosedSkeleton12 w333_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_5 : List Int := [1,1,-6,1,1,-6,-1,-1,-6,-1,-6,1]
private theorem k333_5 : ClosedSkeleton12 w333_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w333_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_5 28 (by decide +kernel))
private def w333_6 : List Int := [-6,1,-6,-6,-1,6,-1,-1,-6,-1,-6,1]
private theorem k333_6 : ClosedSkeleton12 w333_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_7 : List Int := [-1,-6,-1,6,-1,6,-1,-1,-6,-1,-6,1]
private theorem k333_7 : ClosedSkeleton12 w333_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_8 : List Int := [-6,1,-6,-6,1,6,-1,-1,-6,-1,-6,1]
private theorem k333_8 : ClosedSkeleton12 w333_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w333_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_8 28 (by decide +kernel))
private def w333_9 : List Int := [-1,-6,-1,6,1,6,-1,-1,-6,-1,-6,1]
private theorem k333_9 : ClosedSkeleton12 w333_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w333_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w333_9 28 (by decide +kernel))
private def w333_10 : List Int := [6,6,-1,-1,6,6,-1,-1,-6,-1,-6,1]
private theorem k333_10 : ClosedSkeleton12 w333_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w333_11 : List Int := [-1,6,6,-1,6,6,-1,-1,-6,-1,-6,1]
private theorem k333_11 : ClosedSkeleton12 w333_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket333 : List (List Int) := [w333_0,w333_1,w333_2,w333_3,w333_4,w333_5,w333_6,w333_7,w333_8,w333_9,w333_10,w333_11]
private theorem cov333 : dfaShardWords suffix333 6 = bucket333 := by decide +kernel
theorem close333 (v : List Int) (hv : v ∈ dfaShardWords suffix333 6) : ClosedSkeleton12 v := by
  rw [cov333] at hv
  simp only [bucket333,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k333_0
  · exact hv.symm ▸ k333_1
  · exact hv.symm ▸ k333_2
  · exact hv.symm ▸ k333_3
  · exact hv.symm ▸ k333_4
  · exact hv.symm ▸ k333_5
  · exact hv.symm ▸ k333_6
  · exact hv.symm ▸ k333_7
  · exact hv.symm ▸ k333_8
  · exact hv.symm ▸ k333_9
  · exact hv.symm ▸ k333_10
  · exact hv.symm ▸ k333_11
#print axioms close333
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix334 : List Int := [-6,-1,-6,-1,-6,1]
private def w334_0 : List Int := [-1,6,-1,-1,-1,-1,-6,-1,-6,-1,-6,1]
private theorem k334_0 : ClosedSkeleton12 w334_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_1 : List Int := [-6,-6,-6,-1,6,-1,-6,-1,-6,-1,-6,1]
private theorem k334_1 : ClosedSkeleton12 w334_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w334_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_1 28 (by decide +kernel))
private def w334_2 : List Int := [6,6,6,-1,6,-1,-6,-1,-6,-1,-6,1]
private theorem k334_2 : ClosedSkeleton12 w334_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_3 : List Int := [6,6,-1,-6,1,1,-6,-1,-6,-1,-6,1]
private theorem k334_3 : ClosedSkeleton12 w334_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_3 28 (by decide +kernel))
private def w334_4 : List Int := [1,1,6,1,-6,1,-6,-1,-6,-1,-6,1]
private theorem k334_4 : ClosedSkeleton12 w334_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_5 : List Int := [-1,6,1,-6,-6,1,-6,-1,-6,-1,-6,1]
private theorem k334_5 : ClosedSkeleton12 w334_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_5 28 (by decide +kernel))
private def w334_6 : List Int := [1,1,6,1,6,1,-6,-1,-6,-1,-6,1]
private theorem k334_6 : ClosedSkeleton12 w334_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_7 : List Int := [-1,6,1,6,6,1,-6,-1,-6,-1,-6,1]
private theorem k334_7 : ClosedSkeleton12 w334_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w334_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_7 28 (by decide +kernel))
private def w334_8 : List Int := [-1,-1,-6,-6,-1,-6,-6,-1,-6,-1,-6,1]
private theorem k334_8 : ClosedSkeleton12 w334_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_9 : List Int := [1,-6,-6,1,1,-6,-6,-1,-6,-1,-6,1]
private theorem k334_9 : ClosedSkeleton12 w334_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_10 : List Int := [6,-1,-1,6,1,-6,-6,-1,-6,-1,-6,1]
private theorem k334_10 : ClosedSkeleton12 w334_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w334_11 : List Int := [-6,1,-6,-1,-6,-6,-6,-1,-6,-1,-6,1]
private theorem k334_11 : ClosedSkeleton12 w334_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w334_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w334_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w334_11 28 (by decide +kernel))
private def w334_12 : List Int := [6,1,-6,1,-6,-6,-6,-1,-6,-1,-6,1]
private theorem k334_12 : ClosedSkeleton12 w334_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket334 : List (List Int) := [w334_0,w334_1,w334_2,w334_3,w334_4,w334_5,w334_6,w334_7,w334_8,w334_9,w334_10,w334_11,w334_12]
private theorem cov334 : dfaShardWords suffix334 6 = bucket334 := by decide +kernel
theorem close334 (v : List Int) (hv : v ∈ dfaShardWords suffix334 6) : ClosedSkeleton12 v := by
  rw [cov334] at hv
  simp only [bucket334,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k334_0
  · exact hv.symm ▸ k334_1
  · exact hv.symm ▸ k334_2
  · exact hv.symm ▸ k334_3
  · exact hv.symm ▸ k334_4
  · exact hv.symm ▸ k334_5
  · exact hv.symm ▸ k334_6
  · exact hv.symm ▸ k334_7
  · exact hv.symm ▸ k334_8
  · exact hv.symm ▸ k334_9
  · exact hv.symm ▸ k334_10
  · exact hv.symm ▸ k334_11
  · exact hv.symm ▸ k334_12
#print axioms close334
end AK3.Cost13.Batch
