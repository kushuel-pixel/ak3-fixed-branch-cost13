import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix155 : List Int := [6,-1,-6,-6,-6,-1]
private def w155_0 : List Int := [1,6,6,-1,-1,-1,6,-1,-6,-6,-6,-1]
private theorem k155_0 : ClosedSkeleton12 w155_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_1 : List Int := [-1,-1,6,6,-1,-1,6,-1,-6,-6,-6,-1]
private theorem k155_1 : ClosedSkeleton12 w155_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w155_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w155_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w155_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w155_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w155_1 28 (by decide +kernel))
private def w155_2 : List Int := [-6,-1,6,-1,-6,-1,6,-1,-6,-6,-6,-1]
private theorem k155_2 : ClosedSkeleton12 w155_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_3 : List Int := [1,-6,-6,-6,-6,-1,6,-1,-6,-6,-6,-1]
private theorem k155_3 : ClosedSkeleton12 w155_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_4 : List Int := [6,1,6,-1,6,-1,6,-1,-6,-6,-6,-1]
private theorem k155_4 : ClosedSkeleton12 w155_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_5 : List Int := [1,6,6,1,1,1,6,-1,-6,-6,-6,-1]
private theorem k155_5 : ClosedSkeleton12 w155_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_6 : List Int := [-1,-1,6,6,1,1,6,-1,-6,-6,-6,-1]
private theorem k155_6 : ClosedSkeleton12 w155_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_7 : List Int := [-6,-1,6,-1,-6,1,6,-1,-6,-6,-6,-1]
private theorem k155_7 : ClosedSkeleton12 w155_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_8 : List Int := [1,-6,-6,-6,-6,1,6,-1,-6,-6,-6,-1]
private theorem k155_8 : ClosedSkeleton12 w155_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_9 : List Int := [6,1,6,-1,6,1,6,-1,-6,-6,-6,-1]
private theorem k155_9 : ClosedSkeleton12 w155_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_10 : List Int := [6,1,-6,-6,-1,6,6,-1,-6,-6,-6,-1]
private theorem k155_10 : ClosedSkeleton12 w155_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_11 : List Int := [-1,6,-1,6,1,6,6,-1,-6,-6,-6,-1]
private theorem k155_11 : ClosedSkeleton12 w155_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w155_12 : List Int := [1,1,1,1,6,6,6,-1,-6,-6,-6,-1]
private theorem k155_12 : ClosedSkeleton12 w155_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket155 : List (List Int) := [w155_0,w155_1,w155_2,w155_3,w155_4,w155_5,w155_6,w155_7,w155_8,w155_9,w155_10,w155_11,w155_12]
private theorem cov155 : dfaShardWords suffix155 6 = bucket155 := by decide +kernel
theorem close155 (v : List Int) (hv : v ∈ dfaShardWords suffix155 6) : ClosedSkeleton12 v := by
  rw [cov155] at hv
  simp only [bucket155,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k155_0
  · exact hv.symm ▸ k155_1
  · exact hv.symm ▸ k155_2
  · exact hv.symm ▸ k155_3
  · exact hv.symm ▸ k155_4
  · exact hv.symm ▸ k155_5
  · exact hv.symm ▸ k155_6
  · exact hv.symm ▸ k155_7
  · exact hv.symm ▸ k155_8
  · exact hv.symm ▸ k155_9
  · exact hv.symm ▸ k155_10
  · exact hv.symm ▸ k155_11
  · exact hv.symm ▸ k155_12
#print axioms close155
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix156 : List Int := [1,1,-6,-6,-6,-1]
private def w156_0 : List Int := [-6,-1,-6,-6,1,1,1,1,-6,-6,-6,-1]
private theorem k156_0 : ClosedSkeleton12 w156_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_1 : List Int := [-1,6,6,1,6,1,1,1,-6,-6,-6,-1]
private theorem k156_1 : ClosedSkeleton12 w156_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_2 : List Int := [1,6,-1,-1,-1,-6,1,1,-6,-6,-6,-1]
private theorem k156_2 : ClosedSkeleton12 w156_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_3 : List Int := [-6,-6,1,6,-1,-6,1,1,-6,-6,-6,-1]
private theorem k156_3 : ClosedSkeleton12 w156_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w156_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w156_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w156_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w156_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w156_3 28 (by decide +kernel))
private def w156_4 : List Int := [1,6,1,1,1,-6,1,1,-6,-6,-6,-1]
private theorem k156_4 : ClosedSkeleton12 w156_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_5 : List Int := [6,1,6,1,1,-6,1,1,-6,-6,-6,-1]
private theorem k156_5 : ClosedSkeleton12 w156_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_6 : List Int := [-1,-1,-6,-1,-6,-6,1,1,-6,-6,-6,-1]
private theorem k156_6 : ClosedSkeleton12 w156_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w156_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w156_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w156_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w156_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w156_6 28 (by decide +kernel))
private def w156_7 : List Int := [-1,-1,-6,1,-6,-6,1,1,-6,-6,-6,-1]
private theorem k156_7 : ClosedSkeleton12 w156_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_8 : List Int := [1,-6,-1,-1,-1,6,1,1,-6,-6,-6,-1]
private theorem k156_8 : ClosedSkeleton12 w156_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w156_9 : List Int := [1,-6,1,1,1,6,1,1,-6,-6,-6,-1]
private theorem k156_9 : ClosedSkeleton12 w156_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket156 : List (List Int) := [w156_0,w156_1,w156_2,w156_3,w156_4,w156_5,w156_6,w156_7,w156_8,w156_9]
private theorem cov156 : dfaShardWords suffix156 6 = bucket156 := by decide +kernel
theorem close156 (v : List Int) (hv : v ∈ dfaShardWords suffix156 6) : ClosedSkeleton12 v := by
  rw [cov156] at hv
  simp only [bucket156,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k156_0
  · exact hv.symm ▸ k156_1
  · exact hv.symm ▸ k156_2
  · exact hv.symm ▸ k156_3
  · exact hv.symm ▸ k156_4
  · exact hv.symm ▸ k156_5
  · exact hv.symm ▸ k156_6
  · exact hv.symm ▸ k156_7
  · exact hv.symm ▸ k156_8
  · exact hv.symm ▸ k156_9
#print axioms close156
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix157 : List Int := [-6,1,-6,-6,-6,-1]
private def w157_0 : List Int := [-1,-6,-6,-1,-1,-1,-6,1,-6,-6,-6,-1]
private theorem k157_0 : ClosedSkeleton12 w157_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w157_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w157_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_0 28 (by decide +kernel))
private def w157_1 : List Int := [-1,6,-1,-1,-6,-1,-6,1,-6,-6,-6,-1]
private theorem k157_1 : ClosedSkeleton12 w157_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_2 : List Int := [-6,-1,-6,1,-6,-1,-6,1,-6,-6,-6,-1]
private theorem k157_2 : ClosedSkeleton12 w157_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_3 : List Int := [-1,6,-1,-1,6,-1,-6,1,-6,-6,-6,-1]
private theorem k157_3 : ClosedSkeleton12 w157_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_4 : List Int := [-6,-1,-6,1,6,-1,-6,1,-6,-6,-6,-1]
private theorem k157_4 : ClosedSkeleton12 w157_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_5 : List Int := [-1,-6,-6,1,1,1,-6,1,-6,-6,-6,-1]
private theorem k157_5 : ClosedSkeleton12 w157_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_6 : List Int := [1,6,1,1,-6,1,-6,1,-6,-6,-6,-1]
private theorem k157_6 : ClosedSkeleton12 w157_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_7 : List Int := [6,1,6,1,-6,1,-6,1,-6,-6,-6,-1]
private theorem k157_7 : ClosedSkeleton12 w157_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_8 : List Int := [-6,1,-6,-1,6,1,-6,1,-6,-6,-6,-1]
private theorem k157_8 : ClosedSkeleton12 w157_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w157_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_8 28 (by decide +kernel))
private def w157_9 : List Int := [6,1,-6,1,6,1,-6,1,-6,-6,-6,-1]
private theorem k157_9 : ClosedSkeleton12 w157_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w157_10 : List Int := [-6,-1,-1,-1,-1,-6,-6,1,-6,-6,-6,-1]
private theorem k157_10 : ClosedSkeleton12 w157_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w157_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w157_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w157_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w157_10 28 (by decide +kernel))
private def w157_11 : List Int := [-1,-1,-1,-1,-6,-6,-6,1,-6,-6,-6,-1]
private theorem k157_11 : ClosedSkeleton12 w157_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket157 : List (List Int) := [w157_0,w157_1,w157_2,w157_3,w157_4,w157_5,w157_6,w157_7,w157_8,w157_9,w157_10,w157_11]
private theorem cov157 : dfaShardWords suffix157 6 = bucket157 := by decide +kernel
theorem close157 (v : List Int) (hv : v ∈ dfaShardWords suffix157 6) : ClosedSkeleton12 v := by
  rw [cov157] at hv
  simp only [bucket157,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k157_0
  · exact hv.symm ▸ k157_1
  · exact hv.symm ▸ k157_2
  · exact hv.symm ▸ k157_3
  · exact hv.symm ▸ k157_4
  · exact hv.symm ▸ k157_5
  · exact hv.symm ▸ k157_6
  · exact hv.symm ▸ k157_7
  · exact hv.symm ▸ k157_8
  · exact hv.symm ▸ k157_9
  · exact hv.symm ▸ k157_10
  · exact hv.symm ▸ k157_11
#print axioms close157
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix158 : List Int := [6,1,-6,-6,-6,-1]
private def w158_0 : List Int := [6,6,-1,-1,-1,-1,6,1,-6,-6,-6,-1]
private theorem k158_0 : ClosedSkeleton12 w158_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_1 : List Int := [-1,6,6,-1,-1,-1,6,1,-6,-6,-6,-1]
private theorem k158_1 : ClosedSkeleton12 w158_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_2 : List Int := [-6,-1,6,1,-6,-1,6,1,-6,-6,-6,-1]
private theorem k158_2 : ClosedSkeleton12 w158_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_3 : List Int := [6,-1,-6,1,6,-1,6,1,-6,-6,-6,-1]
private theorem k158_3 : ClosedSkeleton12 w158_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_4 : List Int := [6,-1,6,1,6,-1,6,1,-6,-6,-6,-1]
private theorem k158_4 : ClosedSkeleton12 w158_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_5 : List Int := [-1,-1,-1,6,6,-1,6,1,-6,-6,-6,-1]
private theorem k158_5 : ClosedSkeleton12 w158_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_6 : List Int := [1,1,1,6,6,-1,6,1,-6,-6,-6,-1]
private theorem k158_6 : ClosedSkeleton12 w158_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_7 : List Int := [-1,6,6,1,1,1,6,1,-6,-6,-6,-1]
private theorem k158_7 : ClosedSkeleton12 w158_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w158_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w158_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_7 28 (by decide +kernel))
private def w158_8 : List Int := [-6,-6,-6,-6,1,1,6,1,-6,-6,-6,-1]
private theorem k158_8 : ClosedSkeleton12 w158_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_9 : List Int := [-6,1,6,-1,-6,1,6,1,-6,-6,-6,-1]
private theorem k158_9 : ClosedSkeleton12 w158_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w158_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w158_9 28 (by decide +kernel))
private def w158_10 : List Int := [-6,1,6,1,-6,1,6,1,-6,-6,-6,-1]
private theorem k158_10 : ClosedSkeleton12 w158_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_11 : List Int := [6,1,-6,-1,6,1,6,1,-6,-6,-6,-1]
private theorem k158_11 : ClosedSkeleton12 w158_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_12 : List Int := [-1,6,1,-6,-1,6,6,1,-6,-6,-6,-1]
private theorem k158_12 : ClosedSkeleton12 w158_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_13 : List Int := [-1,6,1,6,-1,6,6,1,-6,-6,-6,-1]
private theorem k158_13 : ClosedSkeleton12 w158_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_14 : List Int := [1,6,-1,-6,1,6,6,1,-6,-6,-6,-1]
private theorem k158_14 : ClosedSkeleton12 w158_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_15 : List Int := [-1,-1,-1,-1,6,6,6,1,-6,-6,-6,-1]
private theorem k158_15 : ClosedSkeleton12 w158_15 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w158_16 : List Int := [-6,1,1,6,6,6,6,1,-6,-6,-6,-1]
private theorem k158_16 : ClosedSkeleton12 w158_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket158 : List (List Int) := [w158_0,w158_1,w158_2,w158_3,w158_4,w158_5,w158_6,w158_7,w158_8,w158_9,w158_10,w158_11,w158_12,w158_13,w158_14,w158_15,w158_16]
private theorem cov158 : dfaShardWords suffix158 6 = bucket158 := by decide +kernel
theorem close158 (v : List Int) (hv : v ∈ dfaShardWords suffix158 6) : ClosedSkeleton12 v := by
  rw [cov158] at hv
  simp only [bucket158,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k158_0
  · exact hv.symm ▸ k158_1
  · exact hv.symm ▸ k158_2
  · exact hv.symm ▸ k158_3
  · exact hv.symm ▸ k158_4
  · exact hv.symm ▸ k158_5
  · exact hv.symm ▸ k158_6
  · exact hv.symm ▸ k158_7
  · exact hv.symm ▸ k158_8
  · exact hv.symm ▸ k158_9
  · exact hv.symm ▸ k158_10
  · exact hv.symm ▸ k158_11
  · exact hv.symm ▸ k158_12
  · exact hv.symm ▸ k158_13
  · exact hv.symm ▸ k158_14
  · exact hv.symm ▸ k158_15
  · exact hv.symm ▸ k158_16
#print axioms close158
end AK3.Cost13.Batch
