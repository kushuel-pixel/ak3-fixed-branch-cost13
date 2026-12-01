import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix543 : List Int := [-1,-6,-1,6,-1,-6]
private def w543_0 : List Int := [1,6,6,-1,-1,-6,-1,-6,-1,6,-1,-6]
private theorem k543_0 : ClosedSkeleton12 w543_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_1 : List Int := [-1,-1,6,6,-1,-6,-1,-6,-1,6,-1,-6]
private theorem k543_1 : ClosedSkeleton12 w543_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_2 : List Int := [1,6,6,1,1,-6,-1,-6,-1,6,-1,-6]
private theorem k543_2 : ClosedSkeleton12 w543_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_3 : List Int := [-1,-1,6,6,1,-6,-1,-6,-1,6,-1,-6]
private theorem k543_3 : ClosedSkeleton12 w543_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_4 : List Int := [-6,-1,6,-1,-6,-6,-1,-6,-1,6,-1,-6]
private theorem k543_4 : ClosedSkeleton12 w543_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_5 : List Int := [1,-6,-6,-6,-6,-6,-1,-6,-1,6,-1,-6]
private theorem k543_5 : ClosedSkeleton12 w543_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_6 : List Int := [-1,-1,-1,-1,-1,6,-1,-6,-1,6,-1,-6]
private theorem k543_6 : ClosedSkeleton12 w543_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w543_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w543_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_6 28 (by decide +kernel))
private def w543_7 : List Int := [-6,1,1,6,-1,6,-1,-6,-1,6,-1,-6]
private theorem k543_7 : ClosedSkeleton12 w543_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_8 : List Int := [1,-6,-1,-1,6,6,-1,-6,-1,6,-1,-6]
private theorem k543_8 : ClosedSkeleton12 w543_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w543_9 : List Int := [1,-6,1,1,6,6,-1,-6,-1,6,-1,-6]
private theorem k543_9 : ClosedSkeleton12 w543_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w543_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w543_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w543_9 28 (by decide +kernel))
def bucket543 : List (List Int) := [w543_0,w543_1,w543_2,w543_3,w543_4,w543_5,w543_6,w543_7,w543_8,w543_9]
private theorem cov543 : dfaShardWords suffix543 6 = bucket543 := by decide +kernel
theorem close543 (v : List Int) (hv : v ∈ dfaShardWords suffix543 6) : ClosedSkeleton12 v := by
  rw [cov543] at hv
  simp only [bucket543,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k543_0
  · exact hv.symm ▸ k543_1
  · exact hv.symm ▸ k543_2
  · exact hv.symm ▸ k543_3
  · exact hv.symm ▸ k543_4
  · exact hv.symm ▸ k543_5
  · exact hv.symm ▸ k543_6
  · exact hv.symm ▸ k543_7
  · exact hv.symm ▸ k543_8
  · exact hv.symm ▸ k543_9
#print axioms close543
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix544 : List Int := [1,-6,-1,6,-1,-6]
private def w544_0 : List Int := [1,6,1,1,1,1,1,-6,-1,6,-1,-6]
private theorem k544_0 : ClosedSkeleton12 w544_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_0 28 (by decide +kernel))
private def w544_1 : List Int := [6,1,6,1,1,1,1,-6,-1,6,-1,-6]
private theorem k544_1 : ClosedSkeleton12 w544_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_2 : List Int := [-1,-1,-6,-1,-6,1,1,-6,-1,6,-1,-6]
private theorem k544_2 : ClosedSkeleton12 w544_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_3 : List Int := [-1,-1,-6,1,-6,1,1,-6,-1,6,-1,-6]
private theorem k544_3 : ClosedSkeleton12 w544_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w544_3 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w544_3 10 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_3 28 (by decide +kernel))
private def w544_4 : List Int := [-6,-6,-6,1,6,1,1,-6,-1,6,-1,-6]
private theorem k544_4 : ClosedSkeleton12 w544_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_5 : List Int := [6,6,6,1,6,1,1,-6,-1,6,-1,-6]
private theorem k544_5 : ClosedSkeleton12 w544_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_6 : List Int := [1,-6,-1,6,6,1,1,-6,-1,6,-1,-6]
private theorem k544_6 : ClosedSkeleton12 w544_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_7 : List Int := [1,-6,1,6,6,1,1,-6,-1,6,-1,-6]
private theorem k544_7 : ClosedSkeleton12 w544_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w544_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_7 28 (by decide +kernel))
private def w544_8 : List Int := [-6,-1,-1,-6,1,-6,1,-6,-1,6,-1,-6]
private theorem k544_8 : ClosedSkeleton12 w544_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_8 28 (by decide +kernel))
private def w544_9 : List Int := [6,-1,-6,-1,-6,-6,1,-6,-1,6,-1,-6]
private theorem k544_9 : ClosedSkeleton12 w544_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_10 : List Int := [6,-1,6,-1,-6,-6,1,-6,-1,6,-1,-6]
private theorem k544_10 : ClosedSkeleton12 w544_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_11 : List Int := [6,1,1,-6,-1,6,1,-6,-1,6,-1,-6]
private theorem k544_11 : ClosedSkeleton12 w544_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_12 : List Int := [6,1,1,6,-1,6,1,-6,-1,6,-1,-6]
private theorem k544_12 : ClosedSkeleton12 w544_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w544_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w544_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w544_12 28 (by decide +kernel))
private def w544_13 : List Int := [6,6,6,6,1,6,1,-6,-1,6,-1,-6]
private theorem k544_13 : ClosedSkeleton12 w544_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w544_14 : List Int := [-6,1,-6,1,6,6,1,-6,-1,6,-1,-6]
private theorem k544_14 : ClosedSkeleton12 w544_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket544 : List (List Int) := [w544_0,w544_1,w544_2,w544_3,w544_4,w544_5,w544_6,w544_7,w544_8,w544_9,w544_10,w544_11,w544_12,w544_13,w544_14]
private theorem cov544 : dfaShardWords suffix544 6 = bucket544 := by decide +kernel
theorem close544 (v : List Int) (hv : v ∈ dfaShardWords suffix544 6) : ClosedSkeleton12 v := by
  rw [cov544] at hv
  simp only [bucket544,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k544_0
  · exact hv.symm ▸ k544_1
  · exact hv.symm ▸ k544_2
  · exact hv.symm ▸ k544_3
  · exact hv.symm ▸ k544_4
  · exact hv.symm ▸ k544_5
  · exact hv.symm ▸ k544_6
  · exact hv.symm ▸ k544_7
  · exact hv.symm ▸ k544_8
  · exact hv.symm ▸ k544_9
  · exact hv.symm ▸ k544_10
  · exact hv.symm ▸ k544_11
  · exact hv.symm ▸ k544_12
  · exact hv.symm ▸ k544_13
  · exact hv.symm ▸ k544_14
#print axioms close544
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix545 : List Int := [-6,-6,-1,6,-1,-6]
private def w545_0 : List Int := [1,6,1,6,-1,-1,-6,-6,-1,6,-1,-6]
private theorem k545_0 : ClosedSkeleton12 w545_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_1 : List Int := [6,1,6,6,-1,-1,-6,-6,-1,6,-1,-6]
private theorem k545_1 : ClosedSkeleton12 w545_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w545_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_1 28 (by decide +kernel))
private def w545_2 : List Int := [6,6,-1,-1,-6,-1,-6,-6,-1,6,-1,-6]
private theorem k545_2 : ClosedSkeleton12 w545_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_3 : List Int := [-1,6,6,-1,-6,-1,-6,-6,-1,6,-1,-6]
private theorem k545_3 : ClosedSkeleton12 w545_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_4 : List Int := [-6,-1,-1,6,6,-1,-6,-6,-1,6,-1,-6]
private theorem k545_4 : ClosedSkeleton12 w545_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_4 28 (by decide +kernel))
private def w545_5 : List Int := [-1,-6,-1,-6,1,1,-6,-6,-1,6,-1,-6]
private theorem k545_5 : ClosedSkeleton12 w545_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w545_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_5 28 (by decide +kernel))
private def w545_6 : List Int := [-6,1,6,6,1,1,-6,-6,-1,6,-1,-6]
private theorem k545_6 : ClosedSkeleton12 w545_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_7 : List Int := [-6,-6,-1,-1,-6,1,-6,-6,-1,6,-1,-6]
private theorem k545_7 : ClosedSkeleton12 w545_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w545_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w545_7 28 (by decide +kernel))
private def w545_8 : List Int := [1,-6,-6,1,6,1,-6,-6,-1,6,-1,-6]
private theorem k545_8 : ClosedSkeleton12 w545_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_9 : List Int := [6,-1,-1,6,6,1,-6,-6,-1,6,-1,-6]
private theorem k545_9 : ClosedSkeleton12 w545_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_10 : List Int := [6,6,-1,-6,-1,-6,-6,-6,-1,6,-1,-6]
private theorem k545_10 : ClosedSkeleton12 w545_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_11 : List Int := [-6,-1,-6,1,1,-6,-6,-6,-1,6,-1,-6]
private theorem k545_11 : ClosedSkeleton12 w545_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w545_12 : List Int := [-1,-1,6,-1,-6,-6,-6,-6,-1,6,-1,-6]
private theorem k545_12 : ClosedSkeleton12 w545_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket545 : List (List Int) := [w545_0,w545_1,w545_2,w545_3,w545_4,w545_5,w545_6,w545_7,w545_8,w545_9,w545_10,w545_11,w545_12]
private theorem cov545 : dfaShardWords suffix545 6 = bucket545 := by decide +kernel
theorem close545 (v : List Int) (hv : v ∈ dfaShardWords suffix545 6) : ClosedSkeleton12 v := by
  rw [cov545] at hv
  simp only [bucket545,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k545_0
  · exact hv.symm ▸ k545_1
  · exact hv.symm ▸ k545_2
  · exact hv.symm ▸ k545_3
  · exact hv.symm ▸ k545_4
  · exact hv.symm ▸ k545_5
  · exact hv.symm ▸ k545_6
  · exact hv.symm ▸ k545_7
  · exact hv.symm ▸ k545_8
  · exact hv.symm ▸ k545_9
  · exact hv.symm ▸ k545_10
  · exact hv.symm ▸ k545_11
  · exact hv.symm ▸ k545_12
#print axioms close545
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix546 : List Int := [-1,6,-1,6,-1,-6]
private def w546_0 : List Int := [-6,1,-6,-1,-1,-1,-1,6,-1,6,-1,-6]
private theorem k546_0 : ClosedSkeleton12 w546_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_1 : List Int := [1,6,1,-6,-6,-1,-1,6,-1,6,-1,-6]
private theorem k546_1 : ClosedSkeleton12 w546_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_2 : List Int := [-1,-1,6,1,6,-1,-1,6,-1,6,-1,-6]
private theorem k546_2 : ClosedSkeleton12 w546_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_3 : List Int := [1,1,6,6,-1,-6,-1,6,-1,6,-1,-6]
private theorem k546_3 : ClosedSkeleton12 w546_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_4 : List Int := [-1,6,6,1,1,-6,-1,6,-1,6,-1,-6]
private theorem k546_4 : ClosedSkeleton12 w546_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_5 : List Int := [-6,-6,-6,-6,1,-6,-1,6,-1,6,-1,-6]
private theorem k546_5 : ClosedSkeleton12 w546_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w546_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w546_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w546_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w546_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w546_5 28 (by decide +kernel))
private def w546_6 : List Int := [-6,1,6,-1,-6,-6,-1,6,-1,6,-1,-6]
private theorem k546_6 : ClosedSkeleton12 w546_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_7 : List Int := [-6,1,6,1,-6,-6,-1,6,-1,6,-1,-6]
private theorem k546_7 : ClosedSkeleton12 w546_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_8 : List Int := [-6,-1,-1,6,-1,6,-1,6,-1,6,-1,-6]
private theorem k546_8 : ClosedSkeleton12 w546_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_9 : List Int := [-6,-1,-1,6,1,6,-1,6,-1,6,-1,-6]
private theorem k546_9 : ClosedSkeleton12 w546_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w546_10 : List Int := [-1,-6,1,1,6,6,-1,6,-1,6,-1,-6]
private theorem k546_10 : ClosedSkeleton12 w546_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket546 : List (List Int) := [w546_0,w546_1,w546_2,w546_3,w546_4,w546_5,w546_6,w546_7,w546_8,w546_9,w546_10]
private theorem cov546 : dfaShardWords suffix546 6 = bucket546 := by decide +kernel
theorem close546 (v : List Int) (hv : v ∈ dfaShardWords suffix546 6) : ClosedSkeleton12 v := by
  rw [cov546] at hv
  simp only [bucket546,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k546_0
  · exact hv.symm ▸ k546_1
  · exact hv.symm ▸ k546_2
  · exact hv.symm ▸ k546_3
  · exact hv.symm ▸ k546_4
  · exact hv.symm ▸ k546_5
  · exact hv.symm ▸ k546_6
  · exact hv.symm ▸ k546_7
  · exact hv.symm ▸ k546_8
  · exact hv.symm ▸ k546_9
  · exact hv.symm ▸ k546_10
#print axioms close546
end AK3.Cost13.Batch
