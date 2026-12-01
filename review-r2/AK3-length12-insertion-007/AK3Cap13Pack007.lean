import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix31 : List Int := [1,-6,-1,-6,-1,-1]
private def w31_0 : List Int := [1,6,1,6,1,1,1,-6,-1,-6,-1,-1]
private theorem k31_0 : ClosedSkeleton12 w31_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_1 : List Int := [6,1,6,6,1,1,1,-6,-1,-6,-1,-1]
private theorem k31_1 : ClosedSkeleton12 w31_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w31_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w31_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_1 28 (by decide +kernel))
private def w31_2 : List Int := [-1,-6,-6,-1,-6,1,1,-6,-1,-6,-1,-1]
private theorem k31_2 : ClosedSkeleton12 w31_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_3 : List Int := [1,-6,-6,-1,6,1,1,-6,-1,-6,-1,-1]
private theorem k31_3 : ClosedSkeleton12 w31_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w31_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w31_3 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w31_3 22 gates3 roots3) links3 = false
    have hp : readPairs w31_3 22 gates3 roots3 = [(code 25,code 17),(code 2,code 32),(code 15,code 22),(code 50,code 8),(code 57,code 47),(code 9,code 49),(code 36,code 54),(code 52,code 50),(code 15,code 5),(code 46,code 53),(code 23,code 8),(code 29,code 9),(code 31,code 21),(code 10,code 46),(code 15,code 51),(code 32,code 47),(code 44,code 53),(code 49,code 29)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_3 28 (by decide +kernel))
private def w31_4 : List Int := [-1,-1,-1,-6,1,-6,1,-6,-1,-6,-1,-1]
private theorem k31_4 : ClosedSkeleton12 w31_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_5 : List Int := [1,1,1,-6,1,-6,1,-6,-1,-6,-1,-1]
private theorem k31_5 : ClosedSkeleton12 w31_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_6 : List Int := [-6,1,-6,-6,-6,-6,1,-6,-1,-6,-1,-1]
private theorem k31_6 : ClosedSkeleton12 w31_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_7 : List Int := [-6,1,6,-1,-1,6,1,-6,-1,-6,-1,-1]
private theorem k31_7 : ClosedSkeleton12 w31_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w31_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w31_7 28 (by decide +kernel))
private def w31_8 : List Int := [6,6,1,6,-1,6,1,-6,-1,-6,-1,-1]
private theorem k31_8 : ClosedSkeleton12 w31_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_9 : List Int := [-6,1,6,1,1,6,1,-6,-1,-6,-1,-1]
private theorem k31_9 : ClosedSkeleton12 w31_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_10 : List Int := [6,6,1,6,1,6,1,-6,-1,-6,-1,-1]
private theorem k31_10 : ClosedSkeleton12 w31_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w31_11 : List Int := [1,1,-6,-1,6,6,1,-6,-1,-6,-1,-1]
private theorem k31_11 : ClosedSkeleton12 w31_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket31 : List (List Int) := [w31_0,w31_1,w31_2,w31_3,w31_4,w31_5,w31_6,w31_7,w31_8,w31_9,w31_10,w31_11]
private theorem cov31 : dfaShardWords suffix31 6 = bucket31 := by decide +kernel
theorem close31 (v : List Int) (hv : v ∈ dfaShardWords suffix31 6) : ClosedSkeleton12 v := by
  rw [cov31] at hv
  simp only [bucket31,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k31_0
  · exact hv.symm ▸ k31_1
  · exact hv.symm ▸ k31_2
  · exact hv.symm ▸ k31_3
  · exact hv.symm ▸ k31_4
  · exact hv.symm ▸ k31_5
  · exact hv.symm ▸ k31_6
  · exact hv.symm ▸ k31_7
  · exact hv.symm ▸ k31_8
  · exact hv.symm ▸ k31_9
  · exact hv.symm ▸ k31_10
  · exact hv.symm ▸ k31_11
#print axioms close31
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix32 : List Int := [-6,-6,-1,-6,-1,-1]
private def w32_0 : List Int := [6,6,6,6,-1,-1,-6,-6,-1,-6,-1,-1]
private theorem k32_0 : ClosedSkeleton12 w32_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_1 : List Int := [-6,-6,-1,-6,-6,-1,-6,-6,-1,-6,-1,-1]
private theorem k32_1 : ClosedSkeleton12 w32_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_2 : List Int := [-6,-6,-1,6,6,-1,-6,-6,-1,-6,-1,-1]
private theorem k32_2 : ClosedSkeleton12 w32_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_3 : List Int := [-6,-6,1,1,1,1,-6,-6,-1,-6,-1,-1]
private theorem k32_3 : ClosedSkeleton12 w32_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_4 : List Int := [6,1,1,-6,1,1,-6,-6,-1,-6,-1,-1]
private theorem k32_4 : ClosedSkeleton12 w32_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_5 : List Int := [6,1,1,6,1,1,-6,-6,-1,-6,-1,-1]
private theorem k32_5 : ClosedSkeleton12 w32_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_6 : List Int := [-1,-6,-1,-1,-6,1,-6,-6,-1,-6,-1,-1]
private theorem k32_6 : ClosedSkeleton12 w32_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_7 : List Int := [-1,-1,-1,-6,-6,1,-6,-6,-1,-6,-1,-1]
private theorem k32_7 : ClosedSkeleton12 w32_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_8 : List Int := [1,1,1,-6,-6,1,-6,-6,-1,-6,-1,-1]
private theorem k32_8 : ClosedSkeleton12 w32_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_9 : List Int := [-6,-1,6,1,6,1,-6,-6,-1,-6,-1,-1]
private theorem k32_9 : ClosedSkeleton12 w32_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_10 : List Int := [-1,-1,6,-1,-1,-6,-6,-6,-1,-6,-1,-1]
private theorem k32_10 : ClosedSkeleton12 w32_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w32_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w32_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w32_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w32_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w32_10 28 (by decide +kernel))
private def w32_11 : List Int := [-1,6,-1,6,-1,-6,-6,-6,-1,-6,-1,-1]
private theorem k32_11 : ClosedSkeleton12 w32_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_12 : List Int := [1,-6,-1,-6,1,-6,-6,-6,-1,-6,-1,-1]
private theorem k32_12 : ClosedSkeleton12 w32_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w32_13 : List Int := [1,-6,1,-6,1,-6,-6,-6,-1,-6,-1,-1]
private theorem k32_13 : ClosedSkeleton12 w32_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w32_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w32_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w32_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w32_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w32_13 28 (by decide +kernel))
private def w32_14 : List Int := [6,-1,-1,-6,-6,-6,-6,-6,-1,-6,-1,-1]
private theorem k32_14 : ClosedSkeleton12 w32_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket32 : List (List Int) := [w32_0,w32_1,w32_2,w32_3,w32_4,w32_5,w32_6,w32_7,w32_8,w32_9,w32_10,w32_11,w32_12,w32_13,w32_14]
private theorem cov32 : dfaShardWords suffix32 6 = bucket32 := by decide +kernel
theorem close32 (v : List Int) (hv : v ∈ dfaShardWords suffix32 6) : ClosedSkeleton12 v := by
  rw [cov32] at hv
  simp only [bucket32,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k32_0
  · exact hv.symm ▸ k32_1
  · exact hv.symm ▸ k32_2
  · exact hv.symm ▸ k32_3
  · exact hv.symm ▸ k32_4
  · exact hv.symm ▸ k32_5
  · exact hv.symm ▸ k32_6
  · exact hv.symm ▸ k32_7
  · exact hv.symm ▸ k32_8
  · exact hv.symm ▸ k32_9
  · exact hv.symm ▸ k32_10
  · exact hv.symm ▸ k32_11
  · exact hv.symm ▸ k32_12
  · exact hv.symm ▸ k32_13
  · exact hv.symm ▸ k32_14
#print axioms close32
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix33 : List Int := [-1,6,-1,-6,-1,-1]
private def w33_0 : List Int := [1,6,1,-6,-1,-1,-1,6,-1,-6,-1,-1]
private theorem k33_0 : ClosedSkeleton12 w33_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_1 : List Int := [-1,6,6,1,-6,-1,-1,6,-1,-6,-1,-1]
private theorem k33_1 : ClosedSkeleton12 w33_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_2 : List Int := [-6,-6,-6,-6,-6,-1,-1,6,-1,-6,-1,-1]
private theorem k33_2 : ClosedSkeleton12 w33_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_3 : List Int := [-1,-1,-1,6,-1,-6,-1,6,-1,-6,-1,-1]
private theorem k33_3 : ClosedSkeleton12 w33_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_4 : List Int := [1,1,1,6,-1,-6,-1,6,-1,-6,-1,-1]
private theorem k33_4 : ClosedSkeleton12 w33_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_5 : List Int := [6,-1,-6,-6,-6,-6,-1,6,-1,-6,-1,-1]
private theorem k33_5 : ClosedSkeleton12 w33_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w33_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w33_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w33_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w33_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w33_5 28 (by decide +kernel))
private def w33_6 : List Int := [-1,-1,-1,6,-1,6,-1,6,-1,-6,-1,-1]
private theorem k33_6 : ClosedSkeleton12 w33_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_7 : List Int := [1,1,1,6,-1,6,-1,6,-1,-6,-1,-1]
private theorem k33_7 : ClosedSkeleton12 w33_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w33_8 : List Int := [6,-1,6,6,6,6,-1,6,-1,-6,-1,-1]
private theorem k33_8 : ClosedSkeleton12 w33_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket33 : List (List Int) := [w33_0,w33_1,w33_2,w33_3,w33_4,w33_5,w33_6,w33_7,w33_8]
private theorem cov33 : dfaShardWords suffix33 6 = bucket33 := by decide +kernel
theorem close33 (v : List Int) (hv : v ∈ dfaShardWords suffix33 6) : ClosedSkeleton12 v := by
  rw [cov33] at hv
  simp only [bucket33,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k33_0
  · exact hv.symm ▸ k33_1
  · exact hv.symm ▸ k33_2
  · exact hv.symm ▸ k33_3
  · exact hv.symm ▸ k33_4
  · exact hv.symm ▸ k33_5
  · exact hv.symm ▸ k33_6
  · exact hv.symm ▸ k33_7
  · exact hv.symm ▸ k33_8
#print axioms close33
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix34 : List Int := [1,6,-1,-6,-1,-1]
private def w34_0 : List Int := [1,6,1,-6,1,1,1,6,-1,-6,-1,-1]
private theorem k34_0 : ClosedSkeleton12 w34_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_1 : List Int := [-6,-6,1,1,-6,1,1,6,-1,-6,-1,-1]
private theorem k34_1 : ClosedSkeleton12 w34_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w34_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_1 28 (by decide +kernel))
private def w34_2 : List Int := [6,1,1,-6,-6,1,1,6,-1,-6,-1,-1]
private theorem k34_2 : ClosedSkeleton12 w34_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_2 28 (by decide +kernel))
private def w34_3 : List Int := [-6,-6,1,1,6,1,1,6,-1,-6,-1,-1]
private theorem k34_3 : ClosedSkeleton12 w34_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_3 28 (by decide +kernel))
private def w34_4 : List Int := [6,1,1,6,6,1,1,6,-1,-6,-1,-1]
private theorem k34_4 : ClosedSkeleton12 w34_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_5 : List Int := [-6,-1,6,-1,-1,6,1,6,-1,-6,-1,-1]
private theorem k34_5 : ClosedSkeleton12 w34_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_6 : List Int := [1,-6,-6,-6,-1,6,1,6,-1,-6,-1,-1]
private theorem k34_6 : ClosedSkeleton12 w34_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w34_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_6 28 (by decide +kernel))
private def w34_7 : List Int := [1,6,6,6,-1,6,1,6,-1,-6,-1,-1]
private theorem k34_7 : ClosedSkeleton12 w34_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_8 : List Int := [-1,-6,-6,-6,1,6,1,6,-1,-6,-1,-1]
private theorem k34_8 : ClosedSkeleton12 w34_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_9 : List Int := [6,6,-1,6,1,6,1,6,-1,-6,-1,-1]
private theorem k34_9 : ClosedSkeleton12 w34_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_10 : List Int := [-1,6,6,6,1,6,1,6,-1,-6,-1,-1]
private theorem k34_10 : ClosedSkeleton12 w34_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w34_10 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w34_10 28 (by decide +kernel))
private def w34_11 : List Int := [-6,-1,-1,-1,6,6,1,6,-1,-6,-1,-1]
private theorem k34_11 : ClosedSkeleton12 w34_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_12 : List Int := [-6,1,1,1,6,6,1,6,-1,-6,-1,-1]
private theorem k34_12 : ClosedSkeleton12 w34_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w34_13 : List Int := [1,1,-6,1,6,6,1,6,-1,-6,-1,-1]
private theorem k34_13 : ClosedSkeleton12 w34_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w34_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w34_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w34_13 28 (by decide +kernel))
def bucket34 : List (List Int) := [w34_0,w34_1,w34_2,w34_3,w34_4,w34_5,w34_6,w34_7,w34_8,w34_9,w34_10,w34_11,w34_12,w34_13]
private theorem cov34 : dfaShardWords suffix34 6 = bucket34 := by decide +kernel
theorem close34 (v : List Int) (hv : v ∈ dfaShardWords suffix34 6) : ClosedSkeleton12 v := by
  rw [cov34] at hv
  simp only [bucket34,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k34_0
  · exact hv.symm ▸ k34_1
  · exact hv.symm ▸ k34_2
  · exact hv.symm ▸ k34_3
  · exact hv.symm ▸ k34_4
  · exact hv.symm ▸ k34_5
  · exact hv.symm ▸ k34_6
  · exact hv.symm ▸ k34_7
  · exact hv.symm ▸ k34_8
  · exact hv.symm ▸ k34_9
  · exact hv.symm ▸ k34_10
  · exact hv.symm ▸ k34_11
  · exact hv.symm ▸ k34_12
  · exact hv.symm ▸ k34_13
#print axioms close34
end AK3.Cost13.Batch
