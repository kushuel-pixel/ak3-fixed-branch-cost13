import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix908 : List Int := [-6,-6,-6,-1,6,6]
private def w908_0 : List Int := [-6,-1,6,6,-1,-1,-6,-6,-6,-1,6,6]
private theorem k908_0 : ClosedSkeleton12 w908_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_1 : List Int := [1,-6,-6,-1,-6,-1,-6,-6,-6,-1,6,6]
private theorem k908_1 : ClosedSkeleton12 w908_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w908_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w908_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w908_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w908_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w908_1 28 (by decide +kernel))
private def w908_2 : List Int := [1,6,-1,-6,1,1,-6,-6,-6,-1,6,6]
private theorem k908_2 : ClosedSkeleton12 w908_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_3 : List Int := [6,6,1,1,-6,1,-6,-6,-6,-1,6,6]
private theorem k908_3 : ClosedSkeleton12 w908_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_4 : List Int := [-1,-1,-1,-1,6,1,-6,-6,-6,-1,6,6]
private theorem k908_4 : ClosedSkeleton12 w908_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_5 : List Int := [-6,1,1,6,6,1,-6,-6,-6,-1,6,6]
private theorem k908_5 : ClosedSkeleton12 w908_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_6 : List Int := [-6,-1,-6,-1,-1,-6,-6,-6,-6,-1,6,6]
private theorem k908_6 : ClosedSkeleton12 w908_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_7 : List Int := [6,6,-1,-6,1,-6,-6,-6,-6,-1,6,6]
private theorem k908_7 : ClosedSkeleton12 w908_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_8 : List Int := [1,1,6,1,-6,-6,-6,-6,-6,-1,6,6]
private theorem k908_8 : ClosedSkeleton12 w908_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w908_9 : List Int := [-1,6,1,-6,-6,-6,-6,-6,-6,-1,6,6]
private theorem k908_9 : ClosedSkeleton12 w908_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket908 : List (List Int) := [w908_0,w908_1,w908_2,w908_3,w908_4,w908_5,w908_6,w908_7,w908_8,w908_9]
private theorem cov908 : dfaShardWords suffix908 6 = bucket908 := by decide +kernel
theorem close908 (v : List Int) (hv : v ∈ dfaShardWords suffix908 6) : ClosedSkeleton12 v := by
  rw [cov908] at hv
  simp only [bucket908,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k908_0
  · exact hv.symm ▸ k908_1
  · exact hv.symm ▸ k908_2
  · exact hv.symm ▸ k908_3
  · exact hv.symm ▸ k908_4
  · exact hv.symm ▸ k908_5
  · exact hv.symm ▸ k908_6
  · exact hv.symm ▸ k908_7
  · exact hv.symm ▸ k908_8
  · exact hv.symm ▸ k908_9
#print axioms close908
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix909 : List Int := [-1,-1,6,-1,6,6]
private def w909_0 : List Int := [1,1,6,-1,-1,-1,-1,-1,6,-1,6,6]
private theorem k909_0 : ClosedSkeleton12 w909_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_0 28 (by decide +kernel))
private def w909_1 : List Int := [1,6,-1,-6,-1,-1,-1,-1,6,-1,6,6]
private theorem k909_1 : ClosedSkeleton12 w909_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w909_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_1 28 (by decide +kernel))
private def w909_2 : List Int := [-1,-6,-6,1,-6,-1,-1,-1,6,-1,6,6]
private theorem k909_2 : ClosedSkeleton12 w909_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_3 : List Int := [-1,-6,-6,1,6,-1,-1,-1,6,-1,6,6]
private theorem k909_3 : ClosedSkeleton12 w909_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,-1,6,-1,6,6]
private theorem k909_4 : ClosedSkeleton12 w909_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,-1,6,-1,6,6]
private theorem k909_5 : ClosedSkeleton12 w909_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_6 : List Int := [1,1,1,-6,-1,-6,-1,-1,6,-1,6,6]
private theorem k909_6 : ClosedSkeleton12 w909_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w909_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w909_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w909_6 28 (by decide +kernel))
private def w909_7 : List Int := [-1,-6,1,1,1,-6,-1,-1,6,-1,6,6]
private theorem k909_7 : ClosedSkeleton12 w909_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,-1,6,-1,6,6]
private theorem k909_8 : ClosedSkeleton12 w909_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_9 : List Int := [6,6,6,-1,-6,-6,-1,-1,6,-1,6,6]
private theorem k909_9 : ClosedSkeleton12 w909_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,-1,6,-1,6,6]
private theorem k909_10 : ClosedSkeleton12 w909_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_11 : List Int := [1,-6,-6,-6,1,6,-1,-1,6,-1,6,6]
private theorem k909_11 : ClosedSkeleton12 w909_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w909_12 : List Int := [1,6,6,6,1,6,-1,-1,6,-1,6,6]
private theorem k909_12 : ClosedSkeleton12 w909_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket909 : List (List Int) := [w909_0,w909_1,w909_2,w909_3,w909_4,w909_5,w909_6,w909_7,w909_8,w909_9,w909_10,w909_11,w909_12]
private theorem cov909 : dfaShardWords suffix909 6 = bucket909 := by decide +kernel
theorem close909 (v : List Int) (hv : v ∈ dfaShardWords suffix909 6) : ClosedSkeleton12 v := by
  rw [cov909] at hv
  simp only [bucket909,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k909_0
  · exact hv.symm ▸ k909_1
  · exact hv.symm ▸ k909_2
  · exact hv.symm ▸ k909_3
  · exact hv.symm ▸ k909_4
  · exact hv.symm ▸ k909_5
  · exact hv.symm ▸ k909_6
  · exact hv.symm ▸ k909_7
  · exact hv.symm ▸ k909_8
  · exact hv.symm ▸ k909_9
  · exact hv.symm ▸ k909_10
  · exact hv.symm ▸ k909_11
  · exact hv.symm ▸ k909_12
#print axioms close909
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix910 : List Int := [-6,-1,6,-1,6,6]
private def w910_0 : List Int := [6,-1,-1,6,-1,-1,-6,-1,6,-1,6,6]
private theorem k910_0 : ClosedSkeleton12 w910_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w910_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_0 28 (by decide +kernel))
private def w910_1 : List Int := [1,-6,-1,-1,-6,-1,-6,-1,6,-1,6,6]
private theorem k910_1 : ClosedSkeleton12 w910_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_2 : List Int := [1,-6,1,1,-6,-1,-6,-1,6,-1,6,6]
private theorem k910_2 : ClosedSkeleton12 w910_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_3 : List Int := [-6,-1,6,-1,6,-1,-6,-1,6,-1,6,6]
private theorem k910_3 : ClosedSkeleton12 w910_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_4 : List Int := [1,6,6,6,6,-1,-6,-1,6,-1,6,6]
private theorem k910_4 : ClosedSkeleton12 w910_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_5 : List Int := [-1,-1,-6,-6,1,1,-6,-1,6,-1,6,6]
private theorem k910_5 : ClosedSkeleton12 w910_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_6 : List Int := [-6,1,-6,1,-6,1,-6,-1,6,-1,6,6]
private theorem k910_6 : ClosedSkeleton12 w910_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w910_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_6 28 (by decide +kernel))
private def w910_7 : List Int := [-6,-6,1,-6,-6,1,-6,-1,6,-1,6,6]
private theorem k910_7 : ClosedSkeleton12 w910_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_8 : List Int := [6,-1,-6,-1,6,1,-6,-1,6,-1,6,6]
private theorem k910_8 : ClosedSkeleton12 w910_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_9 : List Int := [6,-1,6,-1,6,1,-6,-1,6,-1,6,6]
private theorem k910_9 : ClosedSkeleton12 w910_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_10 : List Int := [-1,-6,-1,-6,-1,-6,-6,-1,6,-1,6,6]
private theorem k910_10 : ClosedSkeleton12 w910_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_11 : List Int := [-6,1,6,6,-1,-6,-6,-1,6,-1,6,6]
private theorem k910_11 : ClosedSkeleton12 w910_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_12 : List Int := [1,6,1,6,1,-6,-6,-1,6,-1,6,6]
private theorem k910_12 : ClosedSkeleton12 w910_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w910_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w910_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w910_12 28 (by decide +kernel))
private def w910_13 : List Int := [6,1,6,6,1,-6,-6,-1,6,-1,6,6]
private theorem k910_13 : ClosedSkeleton12 w910_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w910_14 : List Int := [-1,-6,-6,-1,-6,-6,-6,-1,6,-1,6,6]
private theorem k910_14 : ClosedSkeleton12 w910_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket910 : List (List Int) := [w910_0,w910_1,w910_2,w910_3,w910_4,w910_5,w910_6,w910_7,w910_8,w910_9,w910_10,w910_11,w910_12,w910_13,w910_14]
private theorem cov910 : dfaShardWords suffix910 6 = bucket910 := by decide +kernel
theorem close910 (v : List Int) (hv : v ∈ dfaShardWords suffix910 6) : ClosedSkeleton12 v := by
  rw [cov910] at hv
  simp only [bucket910,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k910_0
  · exact hv.symm ▸ k910_1
  · exact hv.symm ▸ k910_2
  · exact hv.symm ▸ k910_3
  · exact hv.symm ▸ k910_4
  · exact hv.symm ▸ k910_5
  · exact hv.symm ▸ k910_6
  · exact hv.symm ▸ k910_7
  · exact hv.symm ▸ k910_8
  · exact hv.symm ▸ k910_9
  · exact hv.symm ▸ k910_10
  · exact hv.symm ▸ k910_11
  · exact hv.symm ▸ k910_12
  · exact hv.symm ▸ k910_13
  · exact hv.symm ▸ k910_14
#print axioms close910
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix911 : List Int := [6,-1,6,-1,6,6]
private def w911_0 : List Int := [6,-1,-1,-6,-1,-1,6,-1,6,-1,6,6]
private theorem k911_0 : ClosedSkeleton12 w911_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_1 : List Int := [-1,-6,1,1,-6,-1,6,-1,6,-1,6,6]
private theorem k911_1 : ClosedSkeleton12 w911_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_1 28 (by decide +kernel))
private def w911_2 : List Int := [-6,1,6,-1,6,-1,6,-1,6,-1,6,6]
private theorem k911_2 : ClosedSkeleton12 w911_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w911_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_2 28 (by decide +kernel))
private def w911_3 : List Int := [-6,1,6,1,6,-1,6,-1,6,-1,6,6]
private theorem k911_3 : ClosedSkeleton12 w911_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_4 : List Int := [6,6,1,6,6,-1,6,-1,6,-1,6,6]
private theorem k911_4 : ClosedSkeleton12 w911_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_5 : List Int := [-6,-1,-1,-6,1,1,6,-1,6,-1,6,6]
private theorem k911_5 : ClosedSkeleton12 w911_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w911_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_5 28 (by decide +kernel))
private def w911_6 : List Int := [6,-1,-6,-1,-6,1,6,-1,6,-1,6,6]
private theorem k911_6 : ClosedSkeleton12 w911_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_7 : List Int := [6,-1,6,-1,-6,1,6,-1,6,-1,6,6]
private theorem k911_7 : ClosedSkeleton12 w911_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_7 28 (by decide +kernel))
private def w911_8 : List Int := [1,6,-1,-1,6,1,6,-1,6,-1,6,6]
private theorem k911_8 : ClosedSkeleton12 w911_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w911_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w911_8 28 (by decide +kernel))
private def w911_9 : List Int := [-6,-6,1,6,6,1,6,-1,6,-1,6,6]
private theorem k911_9 : ClosedSkeleton12 w911_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_10 : List Int := [1,-6,-1,-6,-1,6,6,-1,6,-1,6,6]
private theorem k911_10 : ClosedSkeleton12 w911_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_11 : List Int := [1,-6,1,-6,-1,6,6,-1,6,-1,6,6]
private theorem k911_11 : ClosedSkeleton12 w911_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_12 : List Int := [-1,-1,6,1,1,6,6,-1,6,-1,6,6]
private theorem k911_12 : ClosedSkeleton12 w911_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_13 : List Int := [6,1,-6,-6,1,6,6,-1,6,-1,6,6]
private theorem k911_13 : ClosedSkeleton12 w911_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w911_14 : List Int := [-1,-6,-6,-1,6,6,6,-1,6,-1,6,6]
private theorem k911_14 : ClosedSkeleton12 w911_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket911 : List (List Int) := [w911_0,w911_1,w911_2,w911_3,w911_4,w911_5,w911_6,w911_7,w911_8,w911_9,w911_10,w911_11,w911_12,w911_13,w911_14]
private theorem cov911 : dfaShardWords suffix911 6 = bucket911 := by decide +kernel
theorem close911 (v : List Int) (hv : v ∈ dfaShardWords suffix911 6) : ClosedSkeleton12 v := by
  rw [cov911] at hv
  simp only [bucket911,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k911_0
  · exact hv.symm ▸ k911_1
  · exact hv.symm ▸ k911_2
  · exact hv.symm ▸ k911_3
  · exact hv.symm ▸ k911_4
  · exact hv.symm ▸ k911_5
  · exact hv.symm ▸ k911_6
  · exact hv.symm ▸ k911_7
  · exact hv.symm ▸ k911_8
  · exact hv.symm ▸ k911_9
  · exact hv.symm ▸ k911_10
  · exact hv.symm ▸ k911_11
  · exact hv.symm ▸ k911_12
  · exact hv.symm ▸ k911_13
  · exact hv.symm ▸ k911_14
#print axioms close911
end AK3.Cost13.Batch
