import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix375 : List Int := [-1,6,6,1,-6,1]
private def w375_0 : List Int := [-1,6,-1,-6,-1,-1,-1,6,6,1,-6,1]
private theorem k375_0 : ClosedSkeleton12 w375_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_1 : List Int := [1,6,-1,6,-1,-1,-1,6,6,1,-6,1]
private theorem k375_1 : ClosedSkeleton12 w375_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w375_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_1 28 (by decide +kernel))
private def w375_2 : List Int := [-6,-6,-1,-1,-6,-1,-1,6,6,1,-6,1]
private theorem k375_2 : ClosedSkeleton12 w375_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_2 28 (by decide +kernel))
private def w375_3 : List Int := [1,-6,-6,1,6,-1,-1,6,6,1,-6,1]
private theorem k375_3 : ClosedSkeleton12 w375_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_4 : List Int := [6,-1,-1,6,6,-1,-1,6,6,1,-6,1]
private theorem k375_4 : ClosedSkeleton12 w375_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_5 : List Int := [-1,-1,-1,-6,1,-6,-1,6,6,1,-6,1]
private theorem k375_5 : ClosedSkeleton12 w375_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_6 : List Int := [1,1,1,-6,1,-6,-1,6,6,1,-6,1]
private theorem k375_6 : ClosedSkeleton12 w375_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_6 28 (by decide +kernel))
private def w375_7 : List Int := [-6,1,-6,-6,-6,-6,-1,6,6,1,-6,1]
private theorem k375_7 : ClosedSkeleton12 w375_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_8 : List Int := [-6,1,6,-1,-1,6,-1,6,6,1,-6,1]
private theorem k375_8 : ClosedSkeleton12 w375_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w375_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w375_8 22 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w375_8 28 gates3 roots3) links3 = false
    have hp : readPairs w375_8 28 gates3 roots3 = [(code 24,code 26),(code 54,code 5),(code 40,code 14),(code 34,code 48),(code 3,code 26),(code 9,code 22),(code 24,code 48),(code 21,code 51),(code 7,code 55),(code 26,code 34),(code 27,code 48),(code 29,code 5),(code 24,code 34),(code 17,code 22),(code 1,code 33),(code 48,code 26),(code 12,code 34),(code 49,code 51)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w375_9 : List Int := [6,6,1,6,-1,6,-1,6,6,1,-6,1]
private theorem k375_9 : ClosedSkeleton12 w375_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_10 : List Int := [-6,1,6,1,1,6,-1,6,6,1,-6,1]
private theorem k375_10 : ClosedSkeleton12 w375_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_11 : List Int := [6,6,1,6,1,6,-1,6,6,1,-6,1]
private theorem k375_11 : ClosedSkeleton12 w375_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w375_12 : List Int := [1,1,-6,-1,6,6,-1,6,6,1,-6,1]
private theorem k375_12 : ClosedSkeleton12 w375_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket375 : List (List Int) := [w375_0,w375_1,w375_2,w375_3,w375_4,w375_5,w375_6,w375_7,w375_8,w375_9,w375_10,w375_11,w375_12]
private theorem cov375 : dfaShardWords suffix375 6 = bucket375 := by decide +kernel
theorem close375 (v : List Int) (hv : v ∈ dfaShardWords suffix375 6) : ClosedSkeleton12 v := by
  rw [cov375] at hv
  simp only [bucket375,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k375_0
  · exact hv.symm ▸ k375_1
  · exact hv.symm ▸ k375_2
  · exact hv.symm ▸ k375_3
  · exact hv.symm ▸ k375_4
  · exact hv.symm ▸ k375_5
  · exact hv.symm ▸ k375_6
  · exact hv.symm ▸ k375_7
  · exact hv.symm ▸ k375_8
  · exact hv.symm ▸ k375_9
  · exact hv.symm ▸ k375_10
  · exact hv.symm ▸ k375_11
  · exact hv.symm ▸ k375_12
#print axioms close375
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix376 : List Int := [1,6,6,1,-6,1]
private def w376_0 : List Int := [-1,6,-1,-6,1,1,1,6,6,1,-6,1]
private theorem k376_0 : ClosedSkeleton12 w376_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_1 : List Int := [1,6,-1,6,1,1,1,6,6,1,-6,1]
private theorem k376_1 : ClosedSkeleton12 w376_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_2 : List Int := [6,6,-1,-1,-6,1,1,6,6,1,-6,1]
private theorem k376_2 : ClosedSkeleton12 w376_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_3 : List Int := [-1,6,6,-1,-6,1,1,6,6,1,-6,1]
private theorem k376_3 : ClosedSkeleton12 w376_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_4 : List Int := [-6,-1,-1,6,6,1,1,6,6,1,-6,1]
private theorem k376_4 : ClosedSkeleton12 w376_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_5 : List Int := [-6,-6,-1,-6,-1,-6,1,6,6,1,-6,1]
private theorem k376_5 : ClosedSkeleton12 w376_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_6 : List Int := [-6,-6,-1,6,-1,-6,1,6,6,1,-6,1]
private theorem k376_6 : ClosedSkeleton12 w376_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_7 : List Int := [6,-1,-6,1,1,-6,1,6,6,1,-6,1]
private theorem k376_7 : ClosedSkeleton12 w376_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_8 : List Int := [6,-1,6,1,1,-6,1,6,6,1,-6,1]
private theorem k376_8 : ClosedSkeleton12 w376_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_9 : List Int := [-1,-1,-1,6,1,-6,1,6,6,1,-6,1]
private theorem k376_9 : ClosedSkeleton12 w376_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_10 : List Int := [1,1,1,6,1,-6,1,6,6,1,-6,1]
private theorem k376_10 : ClosedSkeleton12 w376_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_11 : List Int := [-1,-1,6,1,-6,-6,1,6,6,1,-6,1]
private theorem k376_11 : ClosedSkeleton12 w376_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w376_12 : List Int := [6,1,-6,-6,-6,-6,1,6,6,1,-6,1]
private theorem k376_12 : ClosedSkeleton12 w376_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket376 : List (List Int) := [w376_0,w376_1,w376_2,w376_3,w376_4,w376_5,w376_6,w376_7,w376_8,w376_9,w376_10,w376_11,w376_12]
private theorem cov376 : dfaShardWords suffix376 6 = bucket376 := by decide +kernel
theorem close376 (v : List Int) (hv : v ∈ dfaShardWords suffix376 6) : ClosedSkeleton12 v := by
  rw [cov376] at hv
  simp only [bucket376,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k376_0
  · exact hv.symm ▸ k376_1
  · exact hv.symm ▸ k376_2
  · exact hv.symm ▸ k376_3
  · exact hv.symm ▸ k376_4
  · exact hv.symm ▸ k376_5
  · exact hv.symm ▸ k376_6
  · exact hv.symm ▸ k376_7
  · exact hv.symm ▸ k376_8
  · exact hv.symm ▸ k376_9
  · exact hv.symm ▸ k376_10
  · exact hv.symm ▸ k376_11
  · exact hv.symm ▸ k376_12
#print axioms close376
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix377 : List Int := [6,6,6,1,-6,1]
private def w377_0 : List Int := [6,-1,-1,6,-1,-1,6,6,6,1,-6,1]
private theorem k377_0 : ClosedSkeleton12 w377_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w377_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_0 28 (by decide +kernel))
private def w377_1 : List Int := [1,-6,-1,-1,-6,-1,6,6,6,1,-6,1]
private theorem k377_1 : ClosedSkeleton12 w377_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_2 : List Int := [1,-6,1,1,-6,-1,6,6,6,1,-6,1]
private theorem k377_2 : ClosedSkeleton12 w377_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_3 : List Int := [-6,-1,6,-1,6,-1,6,6,6,1,-6,1]
private theorem k377_3 : ClosedSkeleton12 w377_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_4 : List Int := [1,6,6,6,6,-1,6,6,6,1,-6,1]
private theorem k377_4 : ClosedSkeleton12 w377_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_5 : List Int := [-1,-1,-6,-6,1,1,6,6,6,1,-6,1]
private theorem k377_5 : ClosedSkeleton12 w377_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w377_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_5 28 (by decide +kernel))
private def w377_6 : List Int := [-6,1,-6,1,-6,1,6,6,6,1,-6,1]
private theorem k377_6 : ClosedSkeleton12 w377_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_7 : List Int := [-6,-6,1,-6,-6,1,6,6,6,1,-6,1]
private theorem k377_7 : ClosedSkeleton12 w377_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_8 : List Int := [6,-1,-6,-1,6,1,6,6,6,1,-6,1]
private theorem k377_8 : ClosedSkeleton12 w377_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_9 : List Int := [6,-1,6,-1,6,1,6,6,6,1,-6,1]
private theorem k377_9 : ClosedSkeleton12 w377_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_10 : List Int := [-6,-1,6,6,-1,6,6,6,6,1,-6,1]
private theorem k377_10 : ClosedSkeleton12 w377_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_11 : List Int := [1,1,6,1,1,6,6,6,6,1,-6,1]
private theorem k377_11 : ClosedSkeleton12 w377_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w377_12 : List Int := [-1,6,1,-6,1,6,6,6,6,1,-6,1]
private theorem k377_12 : ClosedSkeleton12 w377_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w377_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w377_12 28 (by decide +kernel))
private def w377_13 : List Int := [-1,6,1,6,1,6,6,6,6,1,-6,1]
private theorem k377_13 : ClosedSkeleton12 w377_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket377 : List (List Int) := [w377_0,w377_1,w377_2,w377_3,w377_4,w377_5,w377_6,w377_7,w377_8,w377_9,w377_10,w377_11,w377_12,w377_13]
private theorem cov377 : dfaShardWords suffix377 6 = bucket377 := by decide +kernel
theorem close377 (v : List Int) (hv : v ∈ dfaShardWords suffix377 6) : ClosedSkeleton12 v := by
  rw [cov377] at hv
  simp only [bucket377,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k377_0
  · exact hv.symm ▸ k377_1
  · exact hv.symm ▸ k377_2
  · exact hv.symm ▸ k377_3
  · exact hv.symm ▸ k377_4
  · exact hv.symm ▸ k377_5
  · exact hv.symm ▸ k377_6
  · exact hv.symm ▸ k377_7
  · exact hv.symm ▸ k377_8
  · exact hv.symm ▸ k377_9
  · exact hv.symm ▸ k377_10
  · exact hv.symm ▸ k377_11
  · exact hv.symm ▸ k377_12
  · exact hv.symm ▸ k377_13
#print axioms close377
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix378 : List Int := [-1,-1,-1,-6,-6,1]
private def w378_0 : List Int := [1,-6,-1,-1,-1,-1,-1,-1,-1,-6,-6,1]
private theorem k378_0 : ClosedSkeleton12 w378_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_1 : List Int := [-6,-6,-6,1,-6,-1,-1,-1,-1,-6,-6,1]
private theorem k378_1 : ClosedSkeleton12 w378_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_2 : List Int := [6,6,6,1,-6,-1,-1,-1,-1,-6,-6,1]
private theorem k378_2 : ClosedSkeleton12 w378_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_3 : List Int := [-1,-1,-1,-1,-1,-6,-1,-1,-1,-6,-6,1]
private theorem k378_3 : ClosedSkeleton12 w378_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_4 : List Int := [-6,1,1,6,-1,-6,-1,-1,-1,-6,-6,1]
private theorem k378_4 : ClosedSkeleton12 w378_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_5 : List Int := [6,1,6,-1,-6,-6,-1,-1,-1,-6,-6,1]
private theorem k378_5 : ClosedSkeleton12 w378_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w378_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w378_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w378_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w378_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w378_5 28 (by decide +kernel))
private def w378_6 : List Int := [6,-1,-1,6,-1,6,-1,-1,-1,-6,-6,1]
private theorem k378_6 : ClosedSkeleton12 w378_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_7 : List Int := [-6,-1,6,-1,6,6,-1,-1,-1,-6,-6,1]
private theorem k378_7 : ClosedSkeleton12 w378_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w378_8 : List Int := [1,6,6,6,6,6,-1,-1,-1,-6,-6,1]
private theorem k378_8 : ClosedSkeleton12 w378_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket378 : List (List Int) := [w378_0,w378_1,w378_2,w378_3,w378_4,w378_5,w378_6,w378_7,w378_8]
private theorem cov378 : dfaShardWords suffix378 6 = bucket378 := by decide +kernel
theorem close378 (v : List Int) (hv : v ∈ dfaShardWords suffix378 6) : ClosedSkeleton12 v := by
  rw [cov378] at hv
  simp only [bucket378,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k378_0
  · exact hv.symm ▸ k378_1
  · exact hv.symm ▸ k378_2
  · exact hv.symm ▸ k378_3
  · exact hv.symm ▸ k378_4
  · exact hv.symm ▸ k378_5
  · exact hv.symm ▸ k378_6
  · exact hv.symm ▸ k378_7
  · exact hv.symm ▸ k378_8
#print axioms close378
end AK3.Cost13.Batch
