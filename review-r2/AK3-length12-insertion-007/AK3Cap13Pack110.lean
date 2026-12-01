import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix443 : List Int := [6,-1,-6,1,6,1]
private def w443_0 : List Int := [6,-1,-1,-1,6,-1,6,-1,-6,1,6,1]
private theorem k443_0 : ClosedSkeleton12 w443_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w443_1 : List Int := [6,1,1,1,6,-1,6,-1,-6,1,6,1]
private theorem k443_1 : ClosedSkeleton12 w443_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w443_2 : List Int := [-1,-1,-1,-6,1,1,6,-1,-6,1,6,1]
private theorem k443_2 : ClosedSkeleton12 w443_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w443_3 : List Int := [1,1,1,-6,1,1,6,-1,-6,1,6,1]
private theorem k443_3 : ClosedSkeleton12 w443_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w443_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_3 28 (by decide +kernel))
private def w443_4 : List Int := [-6,1,-6,-6,-6,1,6,-1,-6,1,6,1]
private theorem k443_4 : ClosedSkeleton12 w443_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w443_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w443_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w443_4 28 (by decide +kernel))
private def w443_5 : List Int := [-6,1,6,6,6,1,6,-1,-6,1,6,1]
private theorem k443_5 : ClosedSkeleton12 w443_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w443_6 : List Int := [6,6,-1,6,6,6,6,-1,-6,1,6,1]
private theorem k443_6 : ClosedSkeleton12 w443_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w443_7 : List Int := [-1,6,6,6,6,6,6,-1,-6,1,6,1]
private theorem k443_7 : ClosedSkeleton12 w443_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket443 : List (List Int) := [w443_0,w443_1,w443_2,w443_3,w443_4,w443_5,w443_6,w443_7]
private theorem cov443 : dfaShardWords suffix443 6 = bucket443 := by decide +kernel
theorem close443 (v : List Int) (hv : v ∈ dfaShardWords suffix443 6) : ClosedSkeleton12 v := by
  rw [cov443] at hv
  simp only [bucket443,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k443_0
  · exact hv.symm ▸ k443_1
  · exact hv.symm ▸ k443_2
  · exact hv.symm ▸ k443_3
  · exact hv.symm ▸ k443_4
  · exact hv.symm ▸ k443_5
  · exact hv.symm ▸ k443_6
  · exact hv.symm ▸ k443_7
#print axioms close443
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix444 : List Int := [1,1,-6,1,6,1]
private def w444_0 : List Int := [6,1,6,-1,-6,1,1,1,-6,1,6,1]
private theorem k444_0 : ClosedSkeleton12 w444_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_1 : List Int := [1,-6,-1,-1,6,1,1,1,-6,1,6,1]
private theorem k444_1 : ClosedSkeleton12 w444_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_2 : List Int := [1,-6,1,1,6,1,1,1,-6,1,6,1]
private theorem k444_2 : ClosedSkeleton12 w444_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_3 : List Int := [-1,6,1,-6,-1,-6,1,1,-6,1,6,1]
private theorem k444_3 : ClosedSkeleton12 w444_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w444_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w444_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w444_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w444_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w444_3 28 (by decide +kernel))
private def w444_4 : List Int := [-1,6,1,6,-1,-6,1,1,-6,1,6,1]
private theorem k444_4 : ClosedSkeleton12 w444_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_5 : List Int := [1,6,-1,-6,1,-6,1,1,-6,1,6,1]
private theorem k444_5 : ClosedSkeleton12 w444_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_6 : List Int := [6,6,1,1,-6,-6,1,1,-6,1,6,1]
private theorem k444_6 : ClosedSkeleton12 w444_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w444_7 : List Int := [-6,-1,-1,-1,-1,6,1,1,-6,1,6,1]
private theorem k444_7 : ClosedSkeleton12 w444_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket444 : List (List Int) := [w444_0,w444_1,w444_2,w444_3,w444_4,w444_5,w444_6,w444_7]
private theorem cov444 : dfaShardWords suffix444 6 = bucket444 := by decide +kernel
theorem close444 (v : List Int) (hv : v ∈ dfaShardWords suffix444 6) : ClosedSkeleton12 v := by
  rw [cov444] at hv
  simp only [bucket444,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k444_0
  · exact hv.symm ▸ k444_1
  · exact hv.symm ▸ k444_2
  · exact hv.symm ▸ k444_3
  · exact hv.symm ▸ k444_4
  · exact hv.symm ▸ k444_5
  · exact hv.symm ▸ k444_6
  · exact hv.symm ▸ k444_7
#print axioms close444
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix445 : List Int := [-6,1,-6,1,6,1]
private def w445_0 : List Int := [-6,-6,-1,-6,-1,-1,-6,1,-6,1,6,1]
private theorem k445_0 : ClosedSkeleton12 w445_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w445_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w445_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w445_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w445_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w445_0 28 (by decide +kernel))
private def w445_1 : List Int := [-6,-6,-1,6,-1,-1,-6,1,-6,1,6,1]
private theorem k445_1 : ClosedSkeleton12 w445_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_2 : List Int := [-1,-1,6,1,-6,-1,-6,1,-6,1,6,1]
private theorem k445_2 : ClosedSkeleton12 w445_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_3 : List Int := [6,1,-6,-6,-6,-1,-6,1,-6,1,6,1]
private theorem k445_3 : ClosedSkeleton12 w445_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w445_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w445_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w445_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w445_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w445_3 28 (by decide +kernel))
private def w445_4 : List Int := [1,6,1,6,6,-1,-6,1,-6,1,6,1]
private theorem k445_4 : ClosedSkeleton12 w445_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_5 : List Int := [6,1,6,6,6,-1,-6,1,-6,1,6,1]
private theorem k445_5 : ClosedSkeleton12 w445_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_6 : List Int := [6,-1,-6,-6,-6,1,-6,1,-6,1,6,1]
private theorem k445_6 : ClosedSkeleton12 w445_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_7 : List Int := [6,-1,6,6,6,1,-6,1,-6,1,6,1]
private theorem k445_7 : ClosedSkeleton12 w445_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_8 : List Int := [6,6,-1,-1,-1,-6,-6,1,-6,1,6,1]
private theorem k445_8 : ClosedSkeleton12 w445_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_9 : List Int := [-1,6,6,-1,-1,-6,-6,1,-6,1,6,1]
private theorem k445_9 : ClosedSkeleton12 w445_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_10 : List Int := [6,6,1,1,1,-6,-6,1,-6,1,6,1]
private theorem k445_10 : ClosedSkeleton12 w445_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_11 : List Int := [1,1,6,6,1,-6,-6,1,-6,1,6,1]
private theorem k445_11 : ClosedSkeleton12 w445_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w445_12 : List Int := [-6,-1,6,1,-6,-6,-6,1,-6,1,6,1]
private theorem k445_12 : ClosedSkeleton12 w445_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket445 : List (List Int) := [w445_0,w445_1,w445_2,w445_3,w445_4,w445_5,w445_6,w445_7,w445_8,w445_9,w445_10,w445_11,w445_12]
private theorem cov445 : dfaShardWords suffix445 6 = bucket445 := by decide +kernel
theorem close445 (v : List Int) (hv : v ∈ dfaShardWords suffix445 6) : ClosedSkeleton12 v := by
  rw [cov445] at hv
  simp only [bucket445,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k445_0
  · exact hv.symm ▸ k445_1
  · exact hv.symm ▸ k445_2
  · exact hv.symm ▸ k445_3
  · exact hv.symm ▸ k445_4
  · exact hv.symm ▸ k445_5
  · exact hv.symm ▸ k445_6
  · exact hv.symm ▸ k445_7
  · exact hv.symm ▸ k445_8
  · exact hv.symm ▸ k445_9
  · exact hv.symm ▸ k445_10
  · exact hv.symm ▸ k445_11
  · exact hv.symm ▸ k445_12
#print axioms close445
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix446 : List Int := [6,1,-6,1,6,1]
private def w446_0 : List Int := [-6,1,-6,-6,-6,-1,6,1,-6,1,6,1]
private theorem k446_0 : ClosedSkeleton12 w446_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_1 : List Int := [-6,1,6,6,6,-1,6,1,-6,1,6,1]
private theorem k446_1 : ClosedSkeleton12 w446_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w446_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w446_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_1 28 (by decide +kernel))
private def w446_2 : List Int := [-1,-6,1,1,1,1,6,1,-6,1,6,1]
private theorem k446_2 : ClosedSkeleton12 w446_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_3 : List Int := [-6,-6,-6,-1,-6,1,6,1,-6,1,6,1]
private theorem k446_3 : ClosedSkeleton12 w446_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w446_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_3 28 (by decide +kernel))
private def w446_4 : List Int := [6,6,6,-1,-6,1,6,1,-6,1,6,1]
private theorem k446_4 : ClosedSkeleton12 w446_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w446_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w446_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w446_4 28 (by decide +kernel))
private def w446_5 : List Int := [-6,-1,-6,-6,-6,1,6,1,-6,1,6,1]
private theorem k446_5 : ClosedSkeleton12 w446_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_6 : List Int := [-6,-1,6,6,6,1,6,1,-6,1,6,1]
private theorem k446_6 : ClosedSkeleton12 w446_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_7 : List Int := [-6,-6,-1,-1,-1,6,6,1,-6,1,6,1]
private theorem k446_7 : ClosedSkeleton12 w446_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_8 : List Int := [-6,-6,1,1,1,6,6,1,-6,1,6,1]
private theorem k446_8 : ClosedSkeleton12 w446_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_9 : List Int := [6,1,1,-6,1,6,6,1,-6,1,6,1]
private theorem k446_9 : ClosedSkeleton12 w446_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_10 : List Int := [6,1,1,6,1,6,6,1,-6,1,6,1]
private theorem k446_10 : ClosedSkeleton12 w446_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w446_11 : List Int := [-6,-1,6,1,6,6,6,1,-6,1,6,1]
private theorem k446_11 : ClosedSkeleton12 w446_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket446 : List (List Int) := [w446_0,w446_1,w446_2,w446_3,w446_4,w446_5,w446_6,w446_7,w446_8,w446_9,w446_10,w446_11]
private theorem cov446 : dfaShardWords suffix446 6 = bucket446 := by decide +kernel
theorem close446 (v : List Int) (hv : v ∈ dfaShardWords suffix446 6) : ClosedSkeleton12 v := by
  rw [cov446] at hv
  simp only [bucket446,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k446_0
  · exact hv.symm ▸ k446_1
  · exact hv.symm ▸ k446_2
  · exact hv.symm ▸ k446_3
  · exact hv.symm ▸ k446_4
  · exact hv.symm ▸ k446_5
  · exact hv.symm ▸ k446_6
  · exact hv.symm ▸ k446_7
  · exact hv.symm ▸ k446_8
  · exact hv.symm ▸ k446_9
  · exact hv.symm ▸ k446_10
  · exact hv.symm ▸ k446_11
#print axioms close446
end AK3.Cost13.Batch
