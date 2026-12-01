import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix103 : List Int := [-6,1,6,-1,-6,-1]
private def w103_0 : List Int := [-1,-6,-1,-1,-1,-1,-6,1,6,-1,-6,-1]
private theorem k103_0 : ClosedSkeleton12 w103_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_1 : List Int := [-1,-1,-1,-6,-1,-1,-6,1,6,-1,-6,-1]
private theorem k103_1 : ClosedSkeleton12 w103_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_2 : List Int := [1,1,1,-6,-1,-1,-6,1,6,-1,-6,-1]
private theorem k103_2 : ClosedSkeleton12 w103_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_2 28 (by decide +kernel))
private def w103_3 : List Int := [-6,-6,-6,-1,-6,-1,-6,1,6,-1,-6,-1]
private theorem k103_3 : ClosedSkeleton12 w103_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_4 : List Int := [6,6,6,-1,-6,-1,-6,1,6,-1,-6,-1]
private theorem k103_4 : ClosedSkeleton12 w103_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_5 : List Int := [-6,-1,-6,-6,-6,-1,-6,1,6,-1,-6,-1]
private theorem k103_5 : ClosedSkeleton12 w103_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_6 : List Int := [-6,-1,6,6,6,-1,-6,1,6,-1,-6,-1]
private theorem k103_6 : ClosedSkeleton12 w103_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_7 : List Int := [6,-1,-1,-1,6,1,-6,1,6,-1,-6,-1]
private theorem k103_7 : ClosedSkeleton12 w103_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_8 : List Int := [6,1,1,1,6,1,-6,1,6,-1,-6,-1]
private theorem k103_8 : ClosedSkeleton12 w103_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_9 : List Int := [-6,-1,-1,6,-1,-6,-6,1,6,-1,-6,-1]
private theorem k103_9 : ClosedSkeleton12 w103_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w103_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_9 28 (by decide +kernel))
private def w103_10 : List Int := [-6,-1,-1,6,1,-6,-6,1,6,-1,-6,-1]
private theorem k103_10 : ClosedSkeleton12 w103_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_11 : List Int := [6,1,-6,-1,-6,-6,-6,1,6,-1,-6,-1]
private theorem k103_11 : ClosedSkeleton12 w103_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w103_12 : List Int := [6,6,1,-6,-6,-6,-6,1,6,-1,-6,-1]
private theorem k103_12 : ClosedSkeleton12 w103_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w103_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w103_12 28 (by decide +kernel))
def bucket103 : List (List Int) := [w103_0,w103_1,w103_2,w103_3,w103_4,w103_5,w103_6,w103_7,w103_8,w103_9,w103_10,w103_11,w103_12]
private theorem cov103 : dfaShardWords suffix103 6 = bucket103 := by decide +kernel
theorem close103 (v : List Int) (hv : v ∈ dfaShardWords suffix103 6) : ClosedSkeleton12 v := by
  rw [cov103] at hv
  simp only [bucket103,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k103_0
  · exact hv.symm ▸ k103_1
  · exact hv.symm ▸ k103_2
  · exact hv.symm ▸ k103_3
  · exact hv.symm ▸ k103_4
  · exact hv.symm ▸ k103_5
  · exact hv.symm ▸ k103_6
  · exact hv.symm ▸ k103_7
  · exact hv.symm ▸ k103_8
  · exact hv.symm ▸ k103_9
  · exact hv.symm ▸ k103_10
  · exact hv.symm ▸ k103_11
  · exact hv.symm ▸ k103_12
#print axioms close103
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix104 : List Int := [6,1,6,-1,-6,-1]
private def w104_0 : List Int := [-6,1,6,-1,-1,-1,6,1,6,-1,-6,-1]
private theorem k104_0 : ClosedSkeleton12 w104_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_1 : List Int := [6,6,1,6,-1,-1,6,1,6,-1,-6,-1]
private theorem k104_1 : ClosedSkeleton12 w104_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_2 : List Int := [-1,-6,-1,-6,-6,-1,6,1,6,-1,-6,-1]
private theorem k104_2 : ClosedSkeleton12 w104_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_3 : List Int := [1,1,-6,-1,6,-1,6,1,6,-1,-6,-1]
private theorem k104_3 : ClosedSkeleton12 w104_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_4 : List Int := [-6,1,6,1,1,1,6,1,6,-1,-6,-1]
private theorem k104_4 : ClosedSkeleton12 w104_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w104_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w104_4 28 (by decide +kernel))
private def w104_5 : List Int := [6,6,1,6,1,1,6,1,6,-1,-6,-1]
private theorem k104_5 : ClosedSkeleton12 w104_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_6 : List Int := [-1,-6,-1,-6,-6,1,6,1,6,-1,-6,-1]
private theorem k104_6 : ClosedSkeleton12 w104_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w104_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w104_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w104_6 28 (by decide +kernel))
private def w104_7 : List Int := [1,1,-6,-1,6,1,6,1,6,-1,-6,-1]
private theorem k104_7 : ClosedSkeleton12 w104_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_8 : List Int := [1,1,6,6,-1,6,6,1,6,-1,-6,-1]
private theorem k104_8 : ClosedSkeleton12 w104_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_9 : List Int := [-1,6,6,1,1,6,6,1,6,-1,-6,-1]
private theorem k104_9 : ClosedSkeleton12 w104_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_10 : List Int := [-6,-6,-6,-6,1,6,6,1,6,-1,-6,-1]
private theorem k104_10 : ClosedSkeleton12 w104_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w104_11 : List Int := [6,1,-6,-1,6,6,6,1,6,-1,-6,-1]
private theorem k104_11 : ClosedSkeleton12 w104_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket104 : List (List Int) := [w104_0,w104_1,w104_2,w104_3,w104_4,w104_5,w104_6,w104_7,w104_8,w104_9,w104_10,w104_11]
private theorem cov104 : dfaShardWords suffix104 6 = bucket104 := by decide +kernel
theorem close104 (v : List Int) (hv : v ∈ dfaShardWords suffix104 6) : ClosedSkeleton12 v := by
  rw [cov104] at hv
  simp only [bucket104,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k104_0
  · exact hv.symm ▸ k104_1
  · exact hv.symm ▸ k104_2
  · exact hv.symm ▸ k104_3
  · exact hv.symm ▸ k104_4
  · exact hv.symm ▸ k104_5
  · exact hv.symm ▸ k104_6
  · exact hv.symm ▸ k104_7
  · exact hv.symm ▸ k104_8
  · exact hv.symm ▸ k104_9
  · exact hv.symm ▸ k104_10
  · exact hv.symm ▸ k104_11
#print axioms close104
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix105 : List Int := [-1,6,6,-1,-6,-1]
private def w105_0 : List Int := [6,1,-6,-6,-1,-1,-1,6,6,-1,-6,-1]
private theorem k105_0 : ClosedSkeleton12 w105_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_1 : List Int := [1,6,6,-1,-6,-1,-1,6,6,-1,-6,-1]
private theorem k105_1 : ClosedSkeleton12 w105_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w105_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_1 28 (by decide +kernel))
private def w105_2 : List Int := [1,6,6,1,-6,-1,-1,6,6,-1,-6,-1]
private theorem k105_2 : ClosedSkeleton12 w105_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_3 : List Int := [1,1,1,1,6,-1,-1,6,6,-1,-6,-1]
private theorem k105_3 : ClosedSkeleton12 w105_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_4 : List Int := [6,1,-6,-1,-1,-6,-1,6,6,-1,-6,-1]
private theorem k105_4 : ClosedSkeleton12 w105_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w105_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_4 28 (by decide +kernel))
private def w105_5 : List Int := [6,6,1,-6,-1,-6,-1,6,6,-1,-6,-1]
private theorem k105_5 : ClosedSkeleton12 w105_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w105_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w105_5 28 (by decide +kernel))
private def w105_6 : List Int := [-6,1,-6,1,1,-6,-1,6,6,-1,-6,-1]
private theorem k105_6 : ClosedSkeleton12 w105_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_7 : List Int := [-6,-6,1,-6,1,-6,-1,6,6,-1,-6,-1]
private theorem k105_7 : ClosedSkeleton12 w105_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_8 : List Int := [1,1,6,-1,-6,-6,-1,6,6,-1,-6,-1]
private theorem k105_8 : ClosedSkeleton12 w105_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_9 : List Int := [1,6,-1,-6,-6,-6,-1,6,6,-1,-6,-1]
private theorem k105_9 : ClosedSkeleton12 w105_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_10 : List Int := [6,6,-1,-6,-1,6,-1,6,6,-1,-6,-1]
private theorem k105_10 : ClosedSkeleton12 w105_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_11 : List Int := [-6,-1,-6,1,1,6,-1,6,6,-1,-6,-1]
private theorem k105_11 : ClosedSkeleton12 w105_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w105_12 : List Int := [1,6,-1,6,6,6,-1,6,6,-1,-6,-1]
private theorem k105_12 : ClosedSkeleton12 w105_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket105 : List (List Int) := [w105_0,w105_1,w105_2,w105_3,w105_4,w105_5,w105_6,w105_7,w105_8,w105_9,w105_10,w105_11,w105_12]
private theorem cov105 : dfaShardWords suffix105 6 = bucket105 := by decide +kernel
theorem close105 (v : List Int) (hv : v ∈ dfaShardWords suffix105 6) : ClosedSkeleton12 v := by
  rw [cov105] at hv
  simp only [bucket105,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k105_0
  · exact hv.symm ▸ k105_1
  · exact hv.symm ▸ k105_2
  · exact hv.symm ▸ k105_3
  · exact hv.symm ▸ k105_4
  · exact hv.symm ▸ k105_5
  · exact hv.symm ▸ k105_6
  · exact hv.symm ▸ k105_7
  · exact hv.symm ▸ k105_8
  · exact hv.symm ▸ k105_9
  · exact hv.symm ▸ k105_10
  · exact hv.symm ▸ k105_11
  · exact hv.symm ▸ k105_12
#print axioms close105
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix106 : List Int := [1,6,6,-1,-6,-1]
private def w106_0 : List Int := [-1,-1,6,1,1,1,1,6,6,-1,-6,-1]
private theorem k106_0 : ClosedSkeleton12 w106_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_1 : List Int := [6,1,-6,-6,1,1,1,6,6,-1,-6,-1]
private theorem k106_1 : ClosedSkeleton12 w106_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w106_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_1 28 (by decide +kernel))
private def w106_2 : List Int := [-1,-6,-6,-1,6,1,1,6,6,-1,-6,-1]
private theorem k106_2 : ClosedSkeleton12 w106_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_3 : List Int := [1,-6,-1,-1,-1,-6,1,6,6,-1,-6,-1]
private theorem k106_3 : ClosedSkeleton12 w106_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w106_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w106_3 28 (by decide +kernel))
private def w106_4 : List Int := [1,-6,1,1,1,-6,1,6,6,-1,-6,-1]
private theorem k106_4 : ClosedSkeleton12 w106_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_5 : List Int := [-6,-6,-6,1,-6,-6,1,6,6,-1,-6,-1]
private theorem k106_5 : ClosedSkeleton12 w106_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_6 : List Int := [6,6,6,1,-6,-6,1,6,6,-1,-6,-1]
private theorem k106_6 : ClosedSkeleton12 w106_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_7 : List Int := [-1,-6,-6,-6,-1,6,1,6,6,-1,-6,-1]
private theorem k106_7 : ClosedSkeleton12 w106_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w106_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w106_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w106_7 28 (by decide +kernel))
private def w106_8 : List Int := [6,6,-1,6,-1,6,1,6,6,-1,-6,-1]
private theorem k106_8 : ClosedSkeleton12 w106_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_9 : List Int := [-1,6,6,6,-1,6,1,6,6,-1,-6,-1]
private theorem k106_9 : ClosedSkeleton12 w106_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_10 : List Int := [-6,-1,6,1,1,6,1,6,6,-1,-6,-1]
private theorem k106_10 : ClosedSkeleton12 w106_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_11 : List Int := [-1,-1,-6,-1,6,6,1,6,6,-1,-6,-1]
private theorem k106_11 : ClosedSkeleton12 w106_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w106_12 : List Int := [-1,-1,-6,1,6,6,1,6,6,-1,-6,-1]
private theorem k106_12 : ClosedSkeleton12 w106_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket106 : List (List Int) := [w106_0,w106_1,w106_2,w106_3,w106_4,w106_5,w106_6,w106_7,w106_8,w106_9,w106_10,w106_11,w106_12]
private theorem cov106 : dfaShardWords suffix106 6 = bucket106 := by decide +kernel
theorem close106 (v : List Int) (hv : v ∈ dfaShardWords suffix106 6) : ClosedSkeleton12 v := by
  rw [cov106] at hv
  simp only [bucket106,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k106_0
  · exact hv.symm ▸ k106_1
  · exact hv.symm ▸ k106_2
  · exact hv.symm ▸ k106_3
  · exact hv.symm ▸ k106_4
  · exact hv.symm ▸ k106_5
  · exact hv.symm ▸ k106_6
  · exact hv.symm ▸ k106_7
  · exact hv.symm ▸ k106_8
  · exact hv.symm ▸ k106_9
  · exact hv.symm ▸ k106_10
  · exact hv.symm ▸ k106_11
  · exact hv.symm ▸ k106_12
#print axioms close106
end AK3.Cost13.Batch
