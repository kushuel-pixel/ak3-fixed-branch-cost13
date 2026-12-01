import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix916 : List Int := [1,6,6,-1,6,6]
private def w916_0 : List Int := [-6,-1,-6,1,1,1,1,6,6,-1,6,6]
private theorem k916_0 : ClosedSkeleton12 w916_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w916_1 : List Int := [-1,-1,6,-1,-6,1,1,6,6,-1,6,6]
private theorem k916_1 : ClosedSkeleton12 w916_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w916_2 : List Int := [1,6,-1,6,6,1,1,6,6,-1,6,6]
private theorem k916_2 : ClosedSkeleton12 w916_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w916_3 : List Int := [-6,-6,-6,-6,-1,-6,1,6,6,-1,6,6]
private theorem k916_3 : ClosedSkeleton12 w916_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w916_4 : List Int := [-1,-6,-6,-6,-6,-6,1,6,6,-1,6,6]
private theorem k916_4 : ClosedSkeleton12 w916_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w916_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w916_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w916_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w916_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w916_4 28 (by decide +kernel))
private def w916_5 : List Int := [1,1,1,1,1,6,1,6,6,-1,6,6]
private theorem k916_5 : ClosedSkeleton12 w916_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket916 : List (List Int) := [w916_0,w916_1,w916_2,w916_3,w916_4,w916_5]
private theorem cov916 : dfaShardWords suffix916 6 = bucket916 := by decide +kernel
theorem close916 (v : List Int) (hv : v ∈ dfaShardWords suffix916 6) : ClosedSkeleton12 v := by
  rw [cov916] at hv
  simp only [bucket916,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k916_0
  · exact hv.symm ▸ k916_1
  · exact hv.symm ▸ k916_2
  · exact hv.symm ▸ k916_3
  · exact hv.symm ▸ k916_4
  · exact hv.symm ▸ k916_5
#print axioms close916
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix917 : List Int := [6,6,6,-1,6,6]
private def w917_0 : List Int := [-6,-1,6,6,-1,-1,6,6,6,-1,6,6]
private theorem k917_0 : ClosedSkeleton12 w917_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_1 : List Int := [1,-6,-6,-1,-6,-1,6,6,6,-1,6,6]
private theorem k917_1 : ClosedSkeleton12 w917_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_2 : List Int := [1,6,-1,-6,1,1,6,6,6,-1,6,6]
private theorem k917_2 : ClosedSkeleton12 w917_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_3 : List Int := [6,6,1,1,-6,1,6,6,6,-1,6,6]
private theorem k917_3 : ClosedSkeleton12 w917_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_4 : List Int := [-1,-1,-1,-1,6,1,6,6,6,-1,6,6]
private theorem k917_4 : ClosedSkeleton12 w917_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_5 : List Int := [-6,1,1,6,6,1,6,6,6,-1,6,6]
private theorem k917_5 : ClosedSkeleton12 w917_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_6 : List Int := [-6,-1,-6,-1,-1,6,6,6,6,-1,6,6]
private theorem k917_6 : ClosedSkeleton12 w917_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_7 : List Int := [6,6,-1,-6,1,6,6,6,6,-1,6,6]
private theorem k917_7 : ClosedSkeleton12 w917_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_8 : List Int := [1,1,6,1,6,6,6,6,6,-1,6,6]
private theorem k917_8 : ClosedSkeleton12 w917_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w917_9 : List Int := [-1,6,1,6,6,6,6,6,6,-1,6,6]
private theorem k917_9 : ClosedSkeleton12 w917_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket917 : List (List Int) := [w917_0,w917_1,w917_2,w917_3,w917_4,w917_5,w917_6,w917_7,w917_8,w917_9]
private theorem cov917 : dfaShardWords suffix917 6 = bucket917 := by decide +kernel
theorem close917 (v : List Int) (hv : v ∈ dfaShardWords suffix917 6) : ClosedSkeleton12 v := by
  rw [cov917] at hv
  simp only [bucket917,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k917_0
  · exact hv.symm ▸ k917_1
  · exact hv.symm ▸ k917_2
  · exact hv.symm ▸ k917_3
  · exact hv.symm ▸ k917_4
  · exact hv.symm ▸ k917_5
  · exact hv.symm ▸ k917_6
  · exact hv.symm ▸ k917_7
  · exact hv.symm ▸ k917_8
  · exact hv.symm ▸ k917_9
#print axioms close917
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix918 : List Int := [1,1,1,1,6,6]
private def w918_0 : List Int := [6,6,-1,-6,1,1,1,1,1,1,6,6]
private theorem k918_0 : ClosedSkeleton12 w918_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_1 : List Int := [1,1,6,1,-6,1,1,1,1,1,6,6]
private theorem k918_1 : ClosedSkeleton12 w918_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_2 : List Int := [-1,6,1,-6,-6,1,1,1,1,1,6,6]
private theorem k918_2 : ClosedSkeleton12 w918_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w918_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_2 28 (by decide +kernel))
private def w918_3 : List Int := [1,1,6,1,6,1,1,1,1,1,6,6]
private theorem k918_3 : ClosedSkeleton12 w918_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_4 : List Int := [-1,6,1,6,6,1,1,1,1,1,6,6]
private theorem k918_4 : ClosedSkeleton12 w918_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w918_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w918_4 28 (by decide +kernel))
private def w918_5 : List Int := [-1,-1,-6,-6,-1,-6,1,1,1,1,6,6]
private theorem k918_5 : ClosedSkeleton12 w918_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_6 : List Int := [1,-6,-6,1,1,-6,1,1,1,1,6,6]
private theorem k918_6 : ClosedSkeleton12 w918_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_7 : List Int := [6,-1,-1,6,1,-6,1,1,1,1,6,6]
private theorem k918_7 : ClosedSkeleton12 w918_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_8 : List Int := [-6,1,-6,-1,-6,-6,1,1,1,1,6,6]
private theorem k918_8 : ClosedSkeleton12 w918_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_9 : List Int := [6,1,-6,1,-6,-6,1,1,1,1,6,6]
private theorem k918_9 : ClosedSkeleton12 w918_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_10 : List Int := [-6,-1,-1,-6,-1,6,1,1,1,1,6,6]
private theorem k918_10 : ClosedSkeleton12 w918_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_11 : List Int := [6,-1,-1,-6,1,6,1,1,1,1,6,6]
private theorem k918_11 : ClosedSkeleton12 w918_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_12 : List Int := [1,6,1,1,6,6,1,1,1,1,6,6]
private theorem k918_12 : ClosedSkeleton12 w918_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w918_13 : List Int := [6,1,6,1,6,6,1,1,1,1,6,6]
private theorem k918_13 : ClosedSkeleton12 w918_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket918 : List (List Int) := [w918_0,w918_1,w918_2,w918_3,w918_4,w918_5,w918_6,w918_7,w918_8,w918_9,w918_10,w918_11,w918_12,w918_13]
private theorem cov918 : dfaShardWords suffix918 6 = bucket918 := by decide +kernel
theorem close918 (v : List Int) (hv : v ∈ dfaShardWords suffix918 6) : ClosedSkeleton12 v := by
  rw [cov918] at hv
  simp only [bucket918,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k918_0
  · exact hv.symm ▸ k918_1
  · exact hv.symm ▸ k918_2
  · exact hv.symm ▸ k918_3
  · exact hv.symm ▸ k918_4
  · exact hv.symm ▸ k918_5
  · exact hv.symm ▸ k918_6
  · exact hv.symm ▸ k918_7
  · exact hv.symm ▸ k918_8
  · exact hv.symm ▸ k918_9
  · exact hv.symm ▸ k918_10
  · exact hv.symm ▸ k918_11
  · exact hv.symm ▸ k918_12
  · exact hv.symm ▸ k918_13
#print axioms close918
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix919 : List Int := [-6,1,1,1,6,6]
private def w919_0 : List Int := [1,1,-6,-1,-1,-1,-6,1,1,1,6,6]
private theorem k919_0 : ClosedSkeleton12 w919_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w919_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_0 28 (by decide +kernel))
private def w919_1 : List Int := [6,6,6,6,6,-1,-6,1,1,1,6,6]
private theorem k919_1 : ClosedSkeleton12 w919_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w919_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_1 28 (by decide +kernel))
private def w919_2 : List Int := [-6,1,1,1,1,1,-6,1,1,1,6,6]
private theorem k919_2 : ClosedSkeleton12 w919_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w919_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_2 28 (by decide +kernel))
private def w919_3 : List Int := [1,1,-6,1,1,1,-6,1,1,1,6,6]
private theorem k919_3 : ClosedSkeleton12 w919_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w919_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_3 28 (by decide +kernel))
private def w919_4 : List Int := [1,-6,-6,-6,1,-6,-6,1,1,1,6,6]
private theorem k919_4 : ClosedSkeleton12 w919_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w919_5 : List Int := [1,6,6,6,1,-6,-6,1,1,1,6,6]
private theorem k919_5 : ClosedSkeleton12 w919_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w919_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w919_5 28 (by decide +kernel))
def bucket919 : List (List Int) := [w919_0,w919_1,w919_2,w919_3,w919_4,w919_5]
private theorem cov919 : dfaShardWords suffix919 6 = bucket919 := by decide +kernel
theorem close919 (v : List Int) (hv : v ∈ dfaShardWords suffix919 6) : ClosedSkeleton12 v := by
  rw [cov919] at hv
  simp only [bucket919,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k919_0
  · exact hv.symm ▸ k919_1
  · exact hv.symm ▸ k919_2
  · exact hv.symm ▸ k919_3
  · exact hv.symm ▸ k919_4
  · exact hv.symm ▸ k919_5
#print axioms close919
end AK3.Cost13.Batch
