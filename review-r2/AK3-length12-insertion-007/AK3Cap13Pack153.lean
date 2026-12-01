import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix615 : List Int := [1,1,-6,-6,1,-6]
private def w615_0 : List Int := [6,-1,-1,-6,1,1,1,1,-6,-6,1,-6]
private theorem k615_0 : ClosedSkeleton12 w615_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_1 : List Int := [-6,-1,-6,-1,-6,1,1,1,-6,-6,1,-6]
private theorem k615_1 : ClosedSkeleton12 w615_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_2 : List Int := [-1,6,1,1,-6,1,1,1,-6,-6,1,-6]
private theorem k615_2 : ClosedSkeleton12 w615_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_3 : List Int := [1,6,1,1,6,1,1,1,-6,-6,1,-6]
private theorem k615_3 : ClosedSkeleton12 w615_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_4 : List Int := [6,1,6,1,6,1,1,1,-6,-6,1,-6]
private theorem k615_4 : ClosedSkeleton12 w615_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_5 : List Int := [-6,1,1,1,1,-6,1,1,-6,-6,1,-6]
private theorem k615_5 : ClosedSkeleton12 w615_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_6 : List Int := [1,1,-6,1,1,-6,1,1,-6,-6,1,-6]
private theorem k615_6 : ClosedSkeleton12 w615_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_7 : List Int := [-6,1,-6,-6,-1,6,1,1,-6,-6,1,-6]
private theorem k615_7 : ClosedSkeleton12 w615_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w615_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w615_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w615_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w615_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w615_7 28 (by decide +kernel))
private def w615_8 : List Int := [-1,-6,-1,6,-1,6,1,1,-6,-6,1,-6]
private theorem k615_8 : ClosedSkeleton12 w615_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_9 : List Int := [-6,1,-6,-6,1,6,1,1,-6,-6,1,-6]
private theorem k615_9 : ClosedSkeleton12 w615_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_10 : List Int := [-1,-6,-1,6,1,6,1,1,-6,-6,1,-6]
private theorem k615_10 : ClosedSkeleton12 w615_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_11 : List Int := [6,6,-1,-1,6,6,1,1,-6,-6,1,-6]
private theorem k615_11 : ClosedSkeleton12 w615_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w615_12 : List Int := [-1,6,6,-1,6,6,1,1,-6,-6,1,-6]
private theorem k615_12 : ClosedSkeleton12 w615_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket615 : List (List Int) := [w615_0,w615_1,w615_2,w615_3,w615_4,w615_5,w615_6,w615_7,w615_8,w615_9,w615_10,w615_11,w615_12]
private theorem cov615 : dfaShardWords suffix615 6 = bucket615 := by decide +kernel
theorem close615 (v : List Int) (hv : v ∈ dfaShardWords suffix615 6) : ClosedSkeleton12 v := by
  rw [cov615] at hv
  simp only [bucket615,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k615_0
  · exact hv.symm ▸ k615_1
  · exact hv.symm ▸ k615_2
  · exact hv.symm ▸ k615_3
  · exact hv.symm ▸ k615_4
  · exact hv.symm ▸ k615_5
  · exact hv.symm ▸ k615_6
  · exact hv.symm ▸ k615_7
  · exact hv.symm ▸ k615_8
  · exact hv.symm ▸ k615_9
  · exact hv.symm ▸ k615_10
  · exact hv.symm ▸ k615_11
  · exact hv.symm ▸ k615_12
#print axioms close615
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix616 : List Int := [-6,1,-6,-6,1,-6]
private def w616_0 : List Int := [-1,-1,-1,6,-1,-1,-6,1,-6,-6,1,-6]
private theorem k616_0 : ClosedSkeleton12 w616_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_1 : List Int := [1,1,1,6,-1,-1,-6,1,-6,-6,1,-6]
private theorem k616_1 : ClosedSkeleton12 w616_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w616_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w616_1 28 (by decide +kernel))
private def w616_2 : List Int := [6,-1,-6,-6,-6,-1,-6,1,-6,-6,1,-6]
private theorem k616_2 : ClosedSkeleton12 w616_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_3 : List Int := [6,-1,6,6,6,-1,-6,1,-6,-6,1,-6]
private theorem k616_3 : ClosedSkeleton12 w616_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w616_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w616_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w616_3 28 (by decide +kernel))
private def w616_4 : List Int := [-6,-6,-1,-6,1,1,-6,1,-6,-6,1,-6]
private theorem k616_4 : ClosedSkeleton12 w616_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_5 : List Int := [-6,-6,-1,6,1,1,-6,1,-6,-6,1,-6]
private theorem k616_5 : ClosedSkeleton12 w616_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_6 : List Int := [-6,-1,-1,-1,-6,1,-6,1,-6,-6,1,-6]
private theorem k616_6 : ClosedSkeleton12 w616_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_7 : List Int := [-6,1,1,1,-6,1,-6,1,-6,-6,1,-6]
private theorem k616_7 : ClosedSkeleton12 w616_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_8 : List Int := [1,1,-6,1,-6,1,-6,1,-6,-6,1,-6]
private theorem k616_8 : ClosedSkeleton12 w616_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_9 : List Int := [-1,-6,1,6,6,1,-6,1,-6,-6,1,-6]
private theorem k616_9 : ClosedSkeleton12 w616_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_10 : List Int := [1,-6,-6,-1,-1,-6,-6,1,-6,-6,1,-6]
private theorem k616_10 : ClosedSkeleton12 w616_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_11 : List Int := [-1,-1,-6,-6,1,-6,-6,1,-6,-6,1,-6]
private theorem k616_11 : ClosedSkeleton12 w616_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_12 : List Int := [-6,1,-6,1,-6,-6,-6,1,-6,-6,1,-6]
private theorem k616_12 : ClosedSkeleton12 w616_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w616_13 : List Int := [-6,-6,1,-6,-6,-6,-6,1,-6,-6,1,-6]
private theorem k616_13 : ClosedSkeleton12 w616_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket616 : List (List Int) := [w616_0,w616_1,w616_2,w616_3,w616_4,w616_5,w616_6,w616_7,w616_8,w616_9,w616_10,w616_11,w616_12,w616_13]
private theorem cov616 : dfaShardWords suffix616 6 = bucket616 := by decide +kernel
theorem close616 (v : List Int) (hv : v ∈ dfaShardWords suffix616 6) : ClosedSkeleton12 v := by
  rw [cov616] at hv
  simp only [bucket616,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k616_0
  · exact hv.symm ▸ k616_1
  · exact hv.symm ▸ k616_2
  · exact hv.symm ▸ k616_3
  · exact hv.symm ▸ k616_4
  · exact hv.symm ▸ k616_5
  · exact hv.symm ▸ k616_6
  · exact hv.symm ▸ k616_7
  · exact hv.symm ▸ k616_8
  · exact hv.symm ▸ k616_9
  · exact hv.symm ▸ k616_10
  · exact hv.symm ▸ k616_11
  · exact hv.symm ▸ k616_12
  · exact hv.symm ▸ k616_13
#print axioms close616
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix617 : List Int := [6,1,-6,-6,1,-6]
private def w617_0 : List Int := [6,1,6,-1,-1,-1,6,1,-6,-6,1,-6]
private theorem k617_0 : ClosedSkeleton12 w617_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_1 : List Int := [-1,6,-1,-6,-6,-1,6,1,-6,-6,1,-6]
private theorem k617_1 : ClosedSkeleton12 w617_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_2 : List Int := [1,1,6,-1,6,-1,6,1,-6,-6,1,-6]
private theorem k617_2 : ClosedSkeleton12 w617_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w617_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_2 28 (by decide +kernel))
private def w617_3 : List Int := [1,6,1,1,1,1,6,1,-6,-6,1,-6]
private theorem k617_3 : ClosedSkeleton12 w617_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_4 : List Int := [6,1,6,1,1,1,6,1,-6,-6,1,-6]
private theorem k617_4 : ClosedSkeleton12 w617_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w617_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_4 28 (by decide +kernel))
private def w617_5 : List Int := [-1,-1,-6,-1,-6,1,6,1,-6,-6,1,-6]
private theorem k617_5 : ClosedSkeleton12 w617_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_6 : List Int := [-1,-1,-6,1,-6,1,6,1,-6,-6,1,-6]
private theorem k617_6 : ClosedSkeleton12 w617_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_7 : List Int := [-6,-6,-6,1,6,1,6,1,-6,-6,1,-6]
private theorem k617_7 : ClosedSkeleton12 w617_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_8 : List Int := [6,6,6,1,6,1,6,1,-6,-6,1,-6]
private theorem k617_8 : ClosedSkeleton12 w617_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_9 : List Int := [1,-6,-1,6,6,1,6,1,-6,-6,1,-6]
private theorem k617_9 : ClosedSkeleton12 w617_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_10 : List Int := [1,-6,1,6,6,1,6,1,-6,-6,1,-6]
private theorem k617_10 : ClosedSkeleton12 w617_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w617_10 4 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w617_10 10 gates3 roots3) links3 = false
    have hp : readPairs w617_10 10 gates3 roots3 = [(code 39,code 58),(code 16,code 48),(code 54,code 46),(code 19,code 38),(code 34,code 51),(code 42,code 51),(code 19,code 35),(code 42,code 34),(code 21,code 32),(code 4,code 58),(code 26,code 22),(code 18,code 22),(code 4,code 38),(code 18,code 26),(code 17,code 50),(code 39,code 35),(code 48,code 5),(code 16,code 5)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_10 28 (by decide +kernel))
private def w617_11 : List Int := [6,1,1,-6,-1,6,6,1,-6,-6,1,-6]
private theorem k617_11 : ClosedSkeleton12 w617_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_12 : List Int := [6,1,1,6,-1,6,6,1,-6,-6,1,-6]
private theorem k617_12 : ClosedSkeleton12 w617_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w617_13 : List Int := [6,6,6,6,1,6,6,1,-6,-6,1,-6]
private theorem k617_13 : ClosedSkeleton12 w617_13 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w617_13 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_13 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w617_13 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_13 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w617_13 28 (by decide +kernel))
private def w617_14 : List Int := [-6,1,-6,1,6,6,6,1,-6,-6,1,-6]
private theorem k617_14 : ClosedSkeleton12 w617_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket617 : List (List Int) := [w617_0,w617_1,w617_2,w617_3,w617_4,w617_5,w617_6,w617_7,w617_8,w617_9,w617_10,w617_11,w617_12,w617_13,w617_14]
private theorem cov617 : dfaShardWords suffix617 6 = bucket617 := by decide +kernel
theorem close617 (v : List Int) (hv : v ∈ dfaShardWords suffix617 6) : ClosedSkeleton12 v := by
  rw [cov617] at hv
  simp only [bucket617,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k617_0
  · exact hv.symm ▸ k617_1
  · exact hv.symm ▸ k617_2
  · exact hv.symm ▸ k617_3
  · exact hv.symm ▸ k617_4
  · exact hv.symm ▸ k617_5
  · exact hv.symm ▸ k617_6
  · exact hv.symm ▸ k617_7
  · exact hv.symm ▸ k617_8
  · exact hv.symm ▸ k617_9
  · exact hv.symm ▸ k617_10
  · exact hv.symm ▸ k617_11
  · exact hv.symm ▸ k617_12
  · exact hv.symm ▸ k617_13
  · exact hv.symm ▸ k617_14
#print axioms close617
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix618 : List Int := [-1,-6,-6,-6,1,-6]
private def w618_0 : List Int := [1,1,6,-1,-1,-1,-1,-6,-6,-6,1,-6]
private theorem k618_0 : ClosedSkeleton12 w618_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_1 : List Int := [1,6,-1,-6,-1,-1,-1,-6,-6,-6,1,-6]
private theorem k618_1 : ClosedSkeleton12 w618_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_2 : List Int := [-1,-6,-6,1,-6,-1,-1,-6,-6,-6,1,-6]
private theorem k618_2 : ClosedSkeleton12 w618_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_3 : List Int := [-1,-6,-6,1,6,-1,-1,-6,-6,-6,1,-6]
private theorem k618_3 : ClosedSkeleton12 w618_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_4 : List Int := [-1,-6,-1,-1,-1,-6,-1,-6,-6,-6,1,-6]
private theorem k618_4 : ClosedSkeleton12 w618_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_5 : List Int := [-1,-1,-1,-6,-1,-6,-1,-6,-6,-6,1,-6]
private theorem k618_5 : ClosedSkeleton12 w618_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_6 : List Int := [1,1,1,-6,-1,-6,-1,-6,-6,-6,1,-6]
private theorem k618_6 : ClosedSkeleton12 w618_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_7 : List Int := [-1,-6,1,1,1,-6,-1,-6,-6,-6,1,-6]
private theorem k618_7 : ClosedSkeleton12 w618_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_8 : List Int := [-6,-6,-6,-1,-6,-6,-1,-6,-6,-6,1,-6]
private theorem k618_8 : ClosedSkeleton12 w618_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w618_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_8 28 (by decide +kernel))
private def w618_9 : List Int := [6,6,6,-1,-6,-6,-1,-6,-6,-6,1,-6]
private theorem k618_9 : ClosedSkeleton12 w618_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w618_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w618_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w618_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_9 28 (by decide +kernel))
private def w618_10 : List Int := [-6,-1,-6,-6,-6,-6,-1,-6,-6,-6,1,-6]
private theorem k618_10 : ClosedSkeleton12 w618_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w618_11 : List Int := [1,-6,-6,-6,1,6,-1,-6,-6,-6,1,-6]
private theorem k618_11 : ClosedSkeleton12 w618_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w618_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w618_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w618_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w618_11 28 (by decide +kernel))
private def w618_12 : List Int := [1,6,6,6,1,6,-1,-6,-6,-6,1,-6]
private theorem k618_12 : ClosedSkeleton12 w618_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket618 : List (List Int) := [w618_0,w618_1,w618_2,w618_3,w618_4,w618_5,w618_6,w618_7,w618_8,w618_9,w618_10,w618_11,w618_12]
private theorem cov618 : dfaShardWords suffix618 6 = bucket618 := by decide +kernel
theorem close618 (v : List Int) (hv : v ∈ dfaShardWords suffix618 6) : ClosedSkeleton12 v := by
  rw [cov618] at hv
  simp only [bucket618,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k618_0
  · exact hv.symm ▸ k618_1
  · exact hv.symm ▸ k618_2
  · exact hv.symm ▸ k618_3
  · exact hv.symm ▸ k618_4
  · exact hv.symm ▸ k618_5
  · exact hv.symm ▸ k618_6
  · exact hv.symm ▸ k618_7
  · exact hv.symm ▸ k618_8
  · exact hv.symm ▸ k618_9
  · exact hv.symm ▸ k618_10
  · exact hv.symm ▸ k618_11
  · exact hv.symm ▸ k618_12
#print axioms close618
end AK3.Cost13.Batch
