import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix255 : List Int := [1,1,-6,1,1,1]
private def w255_0 : List Int := [1,6,-1,-6,1,1,1,1,-6,1,1,1]
private theorem k255_0 : ClosedSkeleton12 w255_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_1 : List Int := [6,6,1,1,-6,1,1,1,-6,1,1,1]
private theorem k255_1 : ClosedSkeleton12 w255_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_2 : List Int := [-1,-1,-1,-1,6,1,1,1,-6,1,1,1]
private theorem k255_2 : ClosedSkeleton12 w255_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_3 : List Int := [-6,1,1,6,6,1,1,1,-6,1,1,1]
private theorem k255_3 : ClosedSkeleton12 w255_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w255_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w255_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w255_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w255_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w255_3 28 (by decide +kernel))
private def w255_4 : List Int := [-6,-1,-6,-1,-1,-6,1,1,-6,1,1,1]
private theorem k255_4 : ClosedSkeleton12 w255_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_5 : List Int := [6,6,-1,-6,1,-6,1,1,-6,1,1,1]
private theorem k255_5 : ClosedSkeleton12 w255_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_6 : List Int := [1,1,6,1,-6,-6,1,1,-6,1,1,1]
private theorem k255_6 : ClosedSkeleton12 w255_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w255_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w255_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w255_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w255_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w255_6 28 (by decide +kernel))
private def w255_7 : List Int := [-1,6,1,-6,-6,-6,1,1,-6,1,1,1]
private theorem k255_7 : ClosedSkeleton12 w255_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_8 : List Int := [-6,-1,-6,-1,-1,6,1,1,-6,1,1,1]
private theorem k255_8 : ClosedSkeleton12 w255_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_9 : List Int := [6,6,-1,-6,1,6,1,1,-6,1,1,1]
private theorem k255_9 : ClosedSkeleton12 w255_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_10 : List Int := [1,1,6,1,6,6,1,1,-6,1,1,1]
private theorem k255_10 : ClosedSkeleton12 w255_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w255_11 : List Int := [-1,6,1,6,6,6,1,1,-6,1,1,1]
private theorem k255_11 : ClosedSkeleton12 w255_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket255 : List (List Int) := [w255_0,w255_1,w255_2,w255_3,w255_4,w255_5,w255_6,w255_7,w255_8,w255_9,w255_10,w255_11]
private theorem cov255 : dfaShardWords suffix255 6 = bucket255 := by decide +kernel
theorem close255 (v : List Int) (hv : v ∈ dfaShardWords suffix255 6) : ClosedSkeleton12 v := by
  rw [cov255] at hv
  simp only [bucket255,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k255_0
  · exact hv.symm ▸ k255_1
  · exact hv.symm ▸ k255_2
  · exact hv.symm ▸ k255_3
  · exact hv.symm ▸ k255_4
  · exact hv.symm ▸ k255_5
  · exact hv.symm ▸ k255_6
  · exact hv.symm ▸ k255_7
  · exact hv.symm ▸ k255_8
  · exact hv.symm ▸ k255_9
  · exact hv.symm ▸ k255_10
  · exact hv.symm ▸ k255_11
#print axioms close255
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix256 : List Int := [-6,1,-6,1,1,1]
private def w256_0 : List Int := [6,-1,-1,6,-1,-1,-6,1,-6,1,1,1]
private theorem k256_0 : ClosedSkeleton12 w256_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w256_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w256_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_0 28 (by decide +kernel))
private def w256_1 : List Int := [1,-6,-1,-1,-6,-1,-6,1,-6,1,1,1]
private theorem k256_1 : ClosedSkeleton12 w256_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_2 : List Int := [1,-6,1,1,-6,-1,-6,1,-6,1,1,1]
private theorem k256_2 : ClosedSkeleton12 w256_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_3 : List Int := [-6,-1,6,-1,6,-1,-6,1,-6,1,1,1]
private theorem k256_3 : ClosedSkeleton12 w256_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_4 : List Int := [1,6,6,6,6,-1,-6,1,-6,1,1,1]
private theorem k256_4 : ClosedSkeleton12 w256_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_5 : List Int := [-1,-1,-6,-6,1,1,-6,1,-6,1,1,1]
private theorem k256_5 : ClosedSkeleton12 w256_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_6 : List Int := [-6,1,-6,1,-6,1,-6,1,-6,1,1,1]
private theorem k256_6 : ClosedSkeleton12 w256_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w256_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_6 28 (by decide +kernel))
private def w256_7 : List Int := [-6,-6,1,-6,-6,1,-6,1,-6,1,1,1]
private theorem k256_7 : ClosedSkeleton12 w256_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_8 : List Int := [6,-1,-6,-1,6,1,-6,1,-6,1,1,1]
private theorem k256_8 : ClosedSkeleton12 w256_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_9 : List Int := [6,-1,6,-1,6,1,-6,1,-6,1,1,1]
private theorem k256_9 : ClosedSkeleton12 w256_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,1,-6,1,1,1]
private theorem k256_10 : ClosedSkeleton12 w256_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_11 : List Int := [-6,1,6,6,-1,-6,-6,1,-6,1,1,1]
private theorem k256_11 : ClosedSkeleton12 w256_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_12 : List Int := [1,6,1,6,1,-6,-6,1,-6,1,1,1]
private theorem k256_12 : ClosedSkeleton12 w256_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w256_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w256_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w256_12 28 (by decide +kernel))
private def w256_13 : List Int := [6,1,6,6,1,-6,-6,1,-6,1,1,1]
private theorem k256_13 : ClosedSkeleton12 w256_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w256_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,1,-6,1,1,1]
private theorem k256_14 : ClosedSkeleton12 w256_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w256_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w256_14 28 (by decide +kernel))
def bucket256 : List (List Int) := [w256_0,w256_1,w256_2,w256_3,w256_4,w256_5,w256_6,w256_7,w256_8,w256_9,w256_10,w256_11,w256_12,w256_13,w256_14]
private theorem cov256 : dfaShardWords suffix256 6 = bucket256 := by decide +kernel
theorem close256 (v : List Int) (hv : v ∈ dfaShardWords suffix256 6) : ClosedSkeleton12 v := by
  rw [cov256] at hv
  simp only [bucket256,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k256_0
  · exact hv.symm ▸ k256_1
  · exact hv.symm ▸ k256_2
  · exact hv.symm ▸ k256_3
  · exact hv.symm ▸ k256_4
  · exact hv.symm ▸ k256_5
  · exact hv.symm ▸ k256_6
  · exact hv.symm ▸ k256_7
  · exact hv.symm ▸ k256_8
  · exact hv.symm ▸ k256_9
  · exact hv.symm ▸ k256_10
  · exact hv.symm ▸ k256_11
  · exact hv.symm ▸ k256_12
  · exact hv.symm ▸ k256_13
  · exact hv.symm ▸ k256_14
#print axioms close256
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix257 : List Int := [6,1,-6,1,1,1]
private def w257_0 : List Int := [6,-1,-1,-6,-1,-1,6,1,-6,1,1,1]
private theorem k257_0 : ClosedSkeleton12 w257_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_1 : List Int := [-1,-6,1,1,-6,-1,6,1,-6,1,1,1]
private theorem k257_1 : ClosedSkeleton12 w257_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_2 : List Int := [-6,1,6,-1,6,-1,6,1,-6,1,1,1]
private theorem k257_2 : ClosedSkeleton12 w257_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_3 : List Int := [-6,1,6,1,6,-1,6,1,-6,1,1,1]
private theorem k257_3 : ClosedSkeleton12 w257_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w257_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w257_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_3 28 (by decide +kernel))
private def w257_4 : List Int := [6,6,1,6,6,-1,6,1,-6,1,1,1]
private theorem k257_4 : ClosedSkeleton12 w257_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w257_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w257_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_4 28 (by decide +kernel))
private def w257_5 : List Int := [-6,-1,-1,-6,1,1,6,1,-6,1,1,1]
private theorem k257_5 : ClosedSkeleton12 w257_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_6 : List Int := [6,-1,-6,-1,-6,1,6,1,-6,1,1,1]
private theorem k257_6 : ClosedSkeleton12 w257_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w257_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w257_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w257_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_6 28 (by decide +kernel))
private def w257_7 : List Int := [6,-1,6,-1,-6,1,6,1,-6,1,1,1]
private theorem k257_7 : ClosedSkeleton12 w257_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_8 : List Int := [1,6,-1,-1,6,1,6,1,-6,1,1,1]
private theorem k257_8 : ClosedSkeleton12 w257_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_9 : List Int := [-6,-6,1,6,6,1,6,1,-6,1,1,1]
private theorem k257_9 : ClosedSkeleton12 w257_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_10 : List Int := [1,-6,-1,-6,-1,6,6,1,-6,1,1,1]
private theorem k257_10 : ClosedSkeleton12 w257_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_11 : List Int := [1,-6,1,-6,-1,6,6,1,-6,1,1,1]
private theorem k257_11 : ClosedSkeleton12 w257_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_12 : List Int := [-1,-1,6,1,1,6,6,1,-6,1,1,1]
private theorem k257_12 : ClosedSkeleton12 w257_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w257_13 : List Int := [6,1,-6,-6,1,6,6,1,-6,1,1,1]
private theorem k257_13 : ClosedSkeleton12 w257_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w257_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w257_13 28 (by decide +kernel))
private def w257_14 : List Int := [-1,-6,-6,-1,6,6,6,1,-6,1,1,1]
private theorem k257_14 : ClosedSkeleton12 w257_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket257 : List (List Int) := [w257_0,w257_1,w257_2,w257_3,w257_4,w257_5,w257_6,w257_7,w257_8,w257_9,w257_10,w257_11,w257_12,w257_13,w257_14]
private theorem cov257 : dfaShardWords suffix257 6 = bucket257 := by decide +kernel
theorem close257 (v : List Int) (hv : v ∈ dfaShardWords suffix257 6) : ClosedSkeleton12 v := by
  rw [cov257] at hv
  simp only [bucket257,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k257_0
  · exact hv.symm ▸ k257_1
  · exact hv.symm ▸ k257_2
  · exact hv.symm ▸ k257_3
  · exact hv.symm ▸ k257_4
  · exact hv.symm ▸ k257_5
  · exact hv.symm ▸ k257_6
  · exact hv.symm ▸ k257_7
  · exact hv.symm ▸ k257_8
  · exact hv.symm ▸ k257_9
  · exact hv.symm ▸ k257_10
  · exact hv.symm ▸ k257_11
  · exact hv.symm ▸ k257_12
  · exact hv.symm ▸ k257_13
  · exact hv.symm ▸ k257_14
#print axioms close257
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix258 : List Int := [-1,-6,-6,1,1,1]
private def w258_0 : List Int := [-6,1,-6,-6,-6,-1,-1,-6,-6,1,1,1]
private theorem k258_0 : ClosedSkeleton12 w258_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_1 : List Int := [-6,1,6,6,6,-1,-1,-6,-6,1,1,1]
private theorem k258_1 : ClosedSkeleton12 w258_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w258_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w258_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w258_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w258_1 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w258_1 28 (by decide +kernel))
private def w258_2 : List Int := [-6,1,1,6,1,-6,-1,-6,-6,1,1,1]
private theorem k258_2 : ClosedSkeleton12 w258_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_3 : List Int := [6,-1,-6,1,-6,-6,-1,-6,-6,1,1,1]
private theorem k258_3 : ClosedSkeleton12 w258_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_4 : List Int := [6,-1,6,1,-6,-6,-1,-6,-6,1,1,1]
private theorem k258_4 : ClosedSkeleton12 w258_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_5 : List Int := [-6,-6,-1,-1,-1,6,-1,-6,-6,1,1,1]
private theorem k258_5 : ClosedSkeleton12 w258_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_6 : List Int := [-6,-6,1,1,1,6,-1,-6,-6,1,1,1]
private theorem k258_6 : ClosedSkeleton12 w258_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_7 : List Int := [6,1,1,-6,1,6,-1,-6,-6,1,1,1]
private theorem k258_7 : ClosedSkeleton12 w258_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_8 : List Int := [6,1,1,6,1,6,-1,-6,-6,1,1,1]
private theorem k258_8 : ClosedSkeleton12 w258_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w258_9 : List Int := [-6,-1,6,1,6,6,-1,-6,-6,1,1,1]
private theorem k258_9 : ClosedSkeleton12 w258_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket258 : List (List Int) := [w258_0,w258_1,w258_2,w258_3,w258_4,w258_5,w258_6,w258_7,w258_8,w258_9]
private theorem cov258 : dfaShardWords suffix258 6 = bucket258 := by decide +kernel
theorem close258 (v : List Int) (hv : v ∈ dfaShardWords suffix258 6) : ClosedSkeleton12 v := by
  rw [cov258] at hv
  simp only [bucket258,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k258_0
  · exact hv.symm ▸ k258_1
  · exact hv.symm ▸ k258_2
  · exact hv.symm ▸ k258_3
  · exact hv.symm ▸ k258_4
  · exact hv.symm ▸ k258_5
  · exact hv.symm ▸ k258_6
  · exact hv.symm ▸ k258_7
  · exact hv.symm ▸ k258_8
  · exact hv.symm ▸ k258_9
#print axioms close258
end AK3.Cost13.Batch
