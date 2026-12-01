import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix720 : List Int := [-1,-1,-6,-6,-6,-6]
private def w720_0 : List Int := [-1,6,-1,-1,-1,-1,-1,-1,-6,-6,-6,-6]
private theorem k720_0 : ClosedSkeleton12 w720_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w720_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_0 28 (by decide +kernel))
private def w720_1 : List Int := [-6,-6,-6,-1,6,-1,-1,-1,-6,-6,-6,-6]
private theorem k720_1 : ClosedSkeleton12 w720_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_2 : List Int := [6,6,6,-1,6,-1,-1,-1,-6,-6,-6,-6]
private theorem k720_2 : ClosedSkeleton12 w720_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w720_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w720_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w720_2 28 (by decide +kernel))
private def w720_3 : List Int := [-1,-1,-6,-6,-1,-6,-1,-1,-6,-6,-6,-6]
private theorem k720_3 : ClosedSkeleton12 w720_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w720_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w720_3 28 (by decide +kernel))
private def w720_4 : List Int := [1,-6,-6,1,1,-6,-1,-1,-6,-6,-6,-6]
private theorem k720_4 : ClosedSkeleton12 w720_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_5 : List Int := [6,-1,-1,6,1,-6,-1,-1,-6,-6,-6,-6]
private theorem k720_5 : ClosedSkeleton12 w720_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_6 : List Int := [-6,1,-6,-1,-6,-6,-1,-1,-6,-6,-6,-6]
private theorem k720_6 : ClosedSkeleton12 w720_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_7 : List Int := [6,1,-6,1,-6,-6,-1,-1,-6,-6,-6,-6]
private theorem k720_7 : ClosedSkeleton12 w720_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_8 : List Int := [-6,-1,-1,-6,-1,6,-1,-1,-6,-6,-6,-6]
private theorem k720_8 : ClosedSkeleton12 w720_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_9 : List Int := [6,-1,-1,-6,1,6,-1,-1,-6,-6,-6,-6]
private theorem k720_9 : ClosedSkeleton12 w720_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_10 : List Int := [1,6,1,1,6,6,-1,-1,-6,-6,-6,-6]
private theorem k720_10 : ClosedSkeleton12 w720_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w720_11 : List Int := [6,1,6,1,6,6,-1,-1,-6,-6,-6,-6]
private theorem k720_11 : ClosedSkeleton12 w720_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket720 : List (List Int) := [w720_0,w720_1,w720_2,w720_3,w720_4,w720_5,w720_6,w720_7,w720_8,w720_9,w720_10,w720_11]
private theorem cov720 : dfaShardWords suffix720 6 = bucket720 := by decide +kernel
theorem close720 (v : List Int) (hv : v ∈ dfaShardWords suffix720 6) : ClosedSkeleton12 v := by
  rw [cov720] at hv
  simp only [bucket720,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k720_0
  · exact hv.symm ▸ k720_1
  · exact hv.symm ▸ k720_2
  · exact hv.symm ▸ k720_3
  · exact hv.symm ▸ k720_4
  · exact hv.symm ▸ k720_5
  · exact hv.symm ▸ k720_6
  · exact hv.symm ▸ k720_7
  · exact hv.symm ▸ k720_8
  · exact hv.symm ▸ k720_9
  · exact hv.symm ▸ k720_10
  · exact hv.symm ▸ k720_11
#print axioms close720
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix721 : List Int := [-6,-1,-6,-6,-6,-6]
private def w721_0 : List Int := [-6,-1,6,6,-1,-1,-6,-1,-6,-6,-6,-6]
private theorem k721_0 : ClosedSkeleton12 w721_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_1 : List Int := [1,-6,-6,-1,-6,-1,-6,-1,-6,-6,-6,-6]
private theorem k721_1 : ClosedSkeleton12 w721_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_2 : List Int := [1,6,-1,-6,1,1,-6,-1,-6,-6,-6,-6]
private theorem k721_2 : ClosedSkeleton12 w721_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w721_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w721_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w721_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_2 28 (by decide +kernel))
private def w721_3 : List Int := [6,6,1,1,-6,1,-6,-1,-6,-6,-6,-6]
private theorem k721_3 : ClosedSkeleton12 w721_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w721_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w721_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_3 28 (by decide +kernel))
private def w721_4 : List Int := [-1,-1,-1,-1,6,1,-6,-1,-6,-6,-6,-6]
private theorem k721_4 : ClosedSkeleton12 w721_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_5 : List Int := [-6,1,1,6,6,1,-6,-1,-6,-6,-6,-6]
private theorem k721_5 : ClosedSkeleton12 w721_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_6 : List Int := [-6,-1,-6,-1,-1,-6,-6,-1,-6,-6,-6,-6]
private theorem k721_6 : ClosedSkeleton12 w721_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_7 : List Int := [6,6,-1,-6,1,-6,-6,-1,-6,-6,-6,-6]
private theorem k721_7 : ClosedSkeleton12 w721_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_8 : List Int := [1,1,6,1,-6,-6,-6,-1,-6,-6,-6,-6]
private theorem k721_8 : ClosedSkeleton12 w721_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w721_9 : List Int := [-1,6,1,-6,-6,-6,-6,-1,-6,-6,-6,-6]
private theorem k721_9 : ClosedSkeleton12 w721_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w721_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w721_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w721_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w721_9 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w721_9 28 (by decide +kernel))
def bucket721 : List (List Int) := [w721_0,w721_1,w721_2,w721_3,w721_4,w721_5,w721_6,w721_7,w721_8,w721_9]
private theorem cov721 : dfaShardWords suffix721 6 = bucket721 := by decide +kernel
theorem close721 (v : List Int) (hv : v ∈ dfaShardWords suffix721 6) : ClosedSkeleton12 v := by
  rw [cov721] at hv
  simp only [bucket721,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k721_0
  · exact hv.symm ▸ k721_1
  · exact hv.symm ▸ k721_2
  · exact hv.symm ▸ k721_3
  · exact hv.symm ▸ k721_4
  · exact hv.symm ▸ k721_5
  · exact hv.symm ▸ k721_6
  · exact hv.symm ▸ k721_7
  · exact hv.symm ▸ k721_8
  · exact hv.symm ▸ k721_9
#print axioms close721
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix722 : List Int := [6,-1,-6,-6,-6,-6]
private def w722_0 : List Int := [-6,-1,6,6,-1,-1,6,-1,-6,-6,-6,-6]
private theorem k722_0 : ClosedSkeleton12 w722_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_1 : List Int := [1,-6,-6,-1,-6,-1,6,-1,-6,-6,-6,-6]
private theorem k722_1 : ClosedSkeleton12 w722_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_2 : List Int := [1,6,-1,-6,1,1,6,-1,-6,-6,-6,-6]
private theorem k722_2 : ClosedSkeleton12 w722_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_3 : List Int := [6,6,1,1,-6,1,6,-1,-6,-6,-6,-6]
private theorem k722_3 : ClosedSkeleton12 w722_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w722_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w722_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_3 28 (by decide +kernel))
private def w722_4 : List Int := [-1,-1,-1,-1,6,1,6,-1,-6,-6,-6,-6]
private theorem k722_4 : ClosedSkeleton12 w722_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_5 : List Int := [-6,1,1,6,6,1,6,-1,-6,-6,-6,-6]
private theorem k722_5 : ClosedSkeleton12 w722_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_6 : List Int := [-6,-1,-6,-1,-1,6,6,-1,-6,-6,-6,-6]
private theorem k722_6 : ClosedSkeleton12 w722_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_7 : List Int := [6,6,-1,-6,1,6,6,-1,-6,-6,-6,-6]
private theorem k722_7 : ClosedSkeleton12 w722_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_8 : List Int := [1,1,6,1,6,6,6,-1,-6,-6,-6,-6]
private theorem k722_8 : ClosedSkeleton12 w722_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w722_9 : List Int := [-1,6,1,6,6,6,6,-1,-6,-6,-6,-6]
private theorem k722_9 : ClosedSkeleton12 w722_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w722_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w722_9 28 (by decide +kernel))
def bucket722 : List (List Int) := [w722_0,w722_1,w722_2,w722_3,w722_4,w722_5,w722_6,w722_7,w722_8,w722_9]
private theorem cov722 : dfaShardWords suffix722 6 = bucket722 := by decide +kernel
theorem close722 (v : List Int) (hv : v ∈ dfaShardWords suffix722 6) : ClosedSkeleton12 v := by
  rw [cov722] at hv
  simp only [bucket722,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k722_0
  · exact hv.symm ▸ k722_1
  · exact hv.symm ▸ k722_2
  · exact hv.symm ▸ k722_3
  · exact hv.symm ▸ k722_4
  · exact hv.symm ▸ k722_5
  · exact hv.symm ▸ k722_6
  · exact hv.symm ▸ k722_7
  · exact hv.symm ▸ k722_8
  · exact hv.symm ▸ k722_9
#print axioms close722
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix723 : List Int := [1,1,-6,-6,-6,-6]
private def w723_0 : List Int := [-1,6,1,1,1,1,1,1,-6,-6,-6,-6]
private theorem k723_0 : ClosedSkeleton12 w723_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w723_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_0 28 (by decide +kernel))
private def w723_1 : List Int := [-6,-6,-6,-1,6,1,1,1,-6,-6,-6,-6]
private theorem k723_1 : ClosedSkeleton12 w723_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w723_2 : List Int := [6,6,6,-1,6,1,1,1,-6,-6,-6,-6]
private theorem k723_2 : ClosedSkeleton12 w723_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w723_3 : List Int := [-1,-6,-6,-1,-1,-6,1,1,-6,-6,-6,-6]
private theorem k723_3 : ClosedSkeleton12 w723_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w723_4 : List Int := [-6,1,1,-6,1,-6,1,1,-6,-6,-6,-6]
private theorem k723_4 : ClosedSkeleton12 w723_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w723_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w723_4 28 (by decide +kernel))
private def w723_5 : List Int := [1,1,-6,-6,1,-6,1,1,-6,-6,-6,-6]
private theorem k723_5 : ClosedSkeleton12 w723_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w723_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_5 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w723_5 28 gates3 roots3) links3 = false
    have hp : readPairs w723_5 28 gates3 roots3 = [(code 49,code 20),(code 52,code 5),(code 27,code 14),(code 0,code 50),(code 9,code 51),(code 5,code 22),(code 9,code 56),(code 10,code 51),(code 12,code 55),(code 0,code 46),(code 29,code 22),(code 51,code 5),(code 29,code 45),(code 2,code 22),(code 3,code 33),(code 0,code 32),(code 49,code 5),(code 22,code 51)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w723_6 : List Int := [-1,6,-1,-1,-6,-6,1,1,-6,-6,-6,-6]
private theorem k723_6 : ClosedSkeleton12 w723_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w723_7 : List Int := [-6,-1,-6,1,-6,-6,1,1,-6,-6,-6,-6]
private theorem k723_7 : ClosedSkeleton12 w723_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w723_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_7 28 (by decide +kernel))
private def w723_8 : List Int := [-1,-6,-6,-1,-1,6,1,1,-6,-6,-6,-6]
private theorem k723_8 : ClosedSkeleton12 w723_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w723_9 : List Int := [-6,1,1,-6,1,6,1,1,-6,-6,-6,-6]
private theorem k723_9 : ClosedSkeleton12 w723_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w723_10 : List Int := [1,1,-6,-6,1,6,1,1,-6,-6,-6,-6]
private theorem k723_10 : ClosedSkeleton12 w723_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w723_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w723_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_10 28 (by decide +kernel))
private def w723_11 : List Int := [-1,6,-1,-1,6,6,1,1,-6,-6,-6,-6]
private theorem k723_11 : ClosedSkeleton12 w723_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w723_12 : List Int := [-6,-1,-6,1,6,6,1,1,-6,-6,-6,-6]
private theorem k723_12 : ClosedSkeleton12 w723_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w723_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w723_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w723_12 28 (by decide +kernel))
def bucket723 : List (List Int) := [w723_0,w723_1,w723_2,w723_3,w723_4,w723_5,w723_6,w723_7,w723_8,w723_9,w723_10,w723_11,w723_12]
private theorem cov723 : dfaShardWords suffix723 6 = bucket723 := by decide +kernel
theorem close723 (v : List Int) (hv : v ∈ dfaShardWords suffix723 6) : ClosedSkeleton12 v := by
  rw [cov723] at hv
  simp only [bucket723,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k723_0
  · exact hv.symm ▸ k723_1
  · exact hv.symm ▸ k723_2
  · exact hv.symm ▸ k723_3
  · exact hv.symm ▸ k723_4
  · exact hv.symm ▸ k723_5
  · exact hv.symm ▸ k723_6
  · exact hv.symm ▸ k723_7
  · exact hv.symm ▸ k723_8
  · exact hv.symm ▸ k723_9
  · exact hv.symm ▸ k723_10
  · exact hv.symm ▸ k723_11
  · exact hv.symm ▸ k723_12
#print axioms close723
end AK3.Cost13.Batch
