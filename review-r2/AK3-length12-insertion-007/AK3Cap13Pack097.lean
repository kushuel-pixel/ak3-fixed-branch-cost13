import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix391 : List Int := [1,-6,1,-6,-6,1]
private def w391_0 : List Int := [1,1,1,1,1,1,1,-6,1,-6,-6,1]
private theorem k391_0 : ClosedSkeleton12 w391_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w391_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w391_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w391_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w391_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w391_0 28 (by decide +kernel))
private def w391_1 : List Int := [6,6,-1,-6,-6,1,1,-6,1,-6,-6,1]
private theorem k391_1 : ClosedSkeleton12 w391_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w391_2 : List Int := [1,6,1,-6,-1,-6,1,-6,1,-6,-6,1]
private theorem k391_2 : ClosedSkeleton12 w391_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w391_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w391_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w391_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w391_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w391_2 28 (by decide +kernel))
private def w391_3 : List Int := [6,-1,-6,-6,1,-6,1,-6,1,-6,-6,1]
private theorem k391_3 : ClosedSkeleton12 w391_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w391_4 : List Int := [6,-1,6,6,1,-6,1,-6,1,-6,-6,1]
private theorem k391_4 : ClosedSkeleton12 w391_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w391_5 : List Int := [-1,6,6,1,-6,-6,1,-6,1,-6,-6,1]
private theorem k391_5 : ClosedSkeleton12 w391_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w391_6 : List Int := [-6,-6,-6,-6,-6,-6,1,-6,1,-6,-6,1]
private theorem k391_6 : ClosedSkeleton12 w391_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w391_7 : List Int := [1,1,-6,-1,-1,6,1,-6,1,-6,-6,1]
private theorem k391_7 : ClosedSkeleton12 w391_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w391_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w391_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w391_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w391_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w391_7 28 (by decide +kernel))
private def w391_8 : List Int := [6,6,6,6,6,6,1,-6,1,-6,-6,1]
private theorem k391_8 : ClosedSkeleton12 w391_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket391 : List (List Int) := [w391_0,w391_1,w391_2,w391_3,w391_4,w391_5,w391_6,w391_7,w391_8]
private theorem cov391 : dfaShardWords suffix391 6 = bucket391 := by decide +kernel
theorem close391 (v : List Int) (hv : v ∈ dfaShardWords suffix391 6) : ClosedSkeleton12 v := by
  rw [cov391] at hv
  simp only [bucket391,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k391_0
  · exact hv.symm ▸ k391_1
  · exact hv.symm ▸ k391_2
  · exact hv.symm ▸ k391_3
  · exact hv.symm ▸ k391_4
  · exact hv.symm ▸ k391_5
  · exact hv.symm ▸ k391_6
  · exact hv.symm ▸ k391_7
  · exact hv.symm ▸ k391_8
#print axioms close391
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix392 : List Int := [-6,-6,1,-6,-6,1]
private def w392_0 : List Int := [-6,-6,1,6,1,1,-6,-6,1,-6,-6,1]
private theorem k392_0 : ClosedSkeleton12 w392_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_1 : List Int := [-1,6,-1,-6,-6,1,-6,-6,1,-6,-6,1]
private theorem k392_1 : ClosedSkeleton12 w392_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_2 : List Int := [1,1,6,-1,6,1,-6,-6,1,-6,-6,1]
private theorem k392_2 : ClosedSkeleton12 w392_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_3 : List Int := [1,6,6,-1,-1,-6,-6,-6,1,-6,-6,1]
private theorem k392_3 : ClosedSkeleton12 w392_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_4 : List Int := [-1,-1,6,6,-1,-6,-6,-6,1,-6,-6,1]
private theorem k392_4 : ClosedSkeleton12 w392_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_5 : List Int := [1,6,6,1,1,-6,-6,-6,1,-6,-6,1]
private theorem k392_5 : ClosedSkeleton12 w392_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_6 : List Int := [-1,-1,6,6,1,-6,-6,-6,1,-6,-6,1]
private theorem k392_6 : ClosedSkeleton12 w392_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_7 : List Int := [-6,-1,6,-1,-6,-6,-6,-6,1,-6,-6,1]
private theorem k392_7 : ClosedSkeleton12 w392_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w392_8 : List Int := [1,-6,-6,-6,-6,-6,-6,-6,1,-6,-6,1]
private theorem k392_8 : ClosedSkeleton12 w392_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket392 : List (List Int) := [w392_0,w392_1,w392_2,w392_3,w392_4,w392_5,w392_6,w392_7,w392_8]
private theorem cov392 : dfaShardWords suffix392 6 = bucket392 := by decide +kernel
theorem close392 (v : List Int) (hv : v ∈ dfaShardWords suffix392 6) : ClosedSkeleton12 v := by
  rw [cov392] at hv
  simp only [bucket392,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k392_0
  · exact hv.symm ▸ k392_1
  · exact hv.symm ▸ k392_2
  · exact hv.symm ▸ k392_3
  · exact hv.symm ▸ k392_4
  · exact hv.symm ▸ k392_5
  · exact hv.symm ▸ k392_6
  · exact hv.symm ▸ k392_7
  · exact hv.symm ▸ k392_8
#print axioms close392
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix393 : List Int := [-1,6,1,-6,-6,1]
private def w393_0 : List Int := [-1,-1,-6,-6,-1,-1,-1,6,1,-6,-6,1]
private theorem k393_0 : ClosedSkeleton12 w393_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_1 : List Int := [-6,1,-6,-1,-6,-1,-1,6,1,-6,-6,1]
private theorem k393_1 : ClosedSkeleton12 w393_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_1 28 (by decide +kernel))
private def w393_2 : List Int := [6,1,-6,1,-6,-1,-1,6,1,-6,-6,1]
private theorem k393_2 : ClosedSkeleton12 w393_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_3 : List Int := [-6,-1,-6,-1,6,-1,-1,6,1,-6,-6,1]
private theorem k393_3 : ClosedSkeleton12 w393_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_4 : List Int := [-1,6,1,1,6,-1,-1,6,1,-6,-6,1]
private theorem k393_4 : ClosedSkeleton12 w393_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_5 : List Int := [-1,6,-1,-6,-1,-6,-1,6,1,-6,-6,1]
private theorem k393_5 : ClosedSkeleton12 w393_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_6 : List Int := [1,6,-1,6,-1,-6,-1,6,1,-6,-6,1]
private theorem k393_6 : ClosedSkeleton12 w393_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w393_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_6 28 (by decide +kernel))
private def w393_7 : List Int := [-1,-6,-1,-6,1,-6,-1,6,1,-6,-6,1]
private theorem k393_7 : ClosedSkeleton12 w393_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_8 : List Int := [-6,1,6,6,1,-6,-1,6,1,-6,-6,1]
private theorem k393_8 : ClosedSkeleton12 w393_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_8 28 (by decide +kernel))
private def w393_9 : List Int := [-6,-6,-1,-1,-6,-6,-1,6,1,-6,-6,1]
private theorem k393_9 : ClosedSkeleton12 w393_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w393_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_9 28 (by decide +kernel))
private def w393_10 : List Int := [6,-1,-6,-6,-1,6,-1,6,1,-6,-6,1]
private theorem k393_10 : ClosedSkeleton12 w393_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_11 : List Int := [6,-1,6,6,-1,6,-1,6,1,-6,-6,1]
private theorem k393_11 : ClosedSkeleton12 w393_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w393_12 : List Int := [6,1,1,1,1,6,-1,6,1,-6,-6,1]
private theorem k393_12 : ClosedSkeleton12 w393_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w393_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w393_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w393_12 28 (by decide +kernel))
private def w393_13 : List Int := [-1,-6,1,-6,1,6,-1,6,1,-6,-6,1]
private theorem k393_13 : ClosedSkeleton12 w393_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket393 : List (List Int) := [w393_0,w393_1,w393_2,w393_3,w393_4,w393_5,w393_6,w393_7,w393_8,w393_9,w393_10,w393_11,w393_12,w393_13]
private theorem cov393 : dfaShardWords suffix393 6 = bucket393 := by decide +kernel
theorem close393 (v : List Int) (hv : v ∈ dfaShardWords suffix393 6) : ClosedSkeleton12 v := by
  rw [cov393] at hv
  simp only [bucket393,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k393_0
  · exact hv.symm ▸ k393_1
  · exact hv.symm ▸ k393_2
  · exact hv.symm ▸ k393_3
  · exact hv.symm ▸ k393_4
  · exact hv.symm ▸ k393_5
  · exact hv.symm ▸ k393_6
  · exact hv.symm ▸ k393_7
  · exact hv.symm ▸ k393_8
  · exact hv.symm ▸ k393_9
  · exact hv.symm ▸ k393_10
  · exact hv.symm ▸ k393_11
  · exact hv.symm ▸ k393_12
  · exact hv.symm ▸ k393_13
#print axioms close393
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix394 : List Int := [1,6,1,-6,-6,1]
private def w394_0 : List Int := [-1,-1,-6,-6,1,1,1,6,1,-6,-6,1]
private theorem k394_0 : ClosedSkeleton12 w394_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w394_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w394_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w394_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w394_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w394_0 28 (by decide +kernel))
private def w394_1 : List Int := [-6,1,-6,1,-6,1,1,6,1,-6,-6,1]
private theorem k394_1 : ClosedSkeleton12 w394_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_2 : List Int := [-6,-6,1,-6,-6,1,1,6,1,-6,-6,1]
private theorem k394_2 : ClosedSkeleton12 w394_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_3 : List Int := [6,-1,-6,-1,6,1,1,6,1,-6,-6,1]
private theorem k394_3 : ClosedSkeleton12 w394_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_4 : List Int := [6,-1,6,-1,6,1,1,6,1,-6,-6,1]
private theorem k394_4 : ClosedSkeleton12 w394_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_5 : List Int := [-1,-6,-1,-6,-1,-6,1,6,1,-6,-6,1]
private theorem k394_5 : ClosedSkeleton12 w394_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_6 : List Int := [-6,1,6,6,-1,-6,1,6,1,-6,-6,1]
private theorem k394_6 : ClosedSkeleton12 w394_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_7 : List Int := [1,6,1,6,1,-6,1,6,1,-6,-6,1]
private theorem k394_7 : ClosedSkeleton12 w394_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_8 : List Int := [6,1,6,6,1,-6,1,6,1,-6,-6,1]
private theorem k394_8 : ClosedSkeleton12 w394_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_9 : List Int := [-1,-6,-6,-1,-6,-6,1,6,1,-6,-6,1]
private theorem k394_9 : ClosedSkeleton12 w394_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_10 : List Int := [-6,-1,6,6,-1,6,1,6,1,-6,-6,1]
private theorem k394_10 : ClosedSkeleton12 w394_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w394_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w394_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w394_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w394_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w394_10 28 (by decide +kernel))
private def w394_11 : List Int := [1,1,6,1,1,6,1,6,1,-6,-6,1]
private theorem k394_11 : ClosedSkeleton12 w394_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_12 : List Int := [-1,6,1,-6,1,6,1,6,1,-6,-6,1]
private theorem k394_12 : ClosedSkeleton12 w394_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w394_13 : List Int := [-1,6,1,6,1,6,1,6,1,-6,-6,1]
private theorem k394_13 : ClosedSkeleton12 w394_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket394 : List (List Int) := [w394_0,w394_1,w394_2,w394_3,w394_4,w394_5,w394_6,w394_7,w394_8,w394_9,w394_10,w394_11,w394_12,w394_13]
private theorem cov394 : dfaShardWords suffix394 6 = bucket394 := by decide +kernel
theorem close394 (v : List Int) (hv : v ∈ dfaShardWords suffix394 6) : ClosedSkeleton12 v := by
  rw [cov394] at hv
  simp only [bucket394,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k394_0
  · exact hv.symm ▸ k394_1
  · exact hv.symm ▸ k394_2
  · exact hv.symm ▸ k394_3
  · exact hv.symm ▸ k394_4
  · exact hv.symm ▸ k394_5
  · exact hv.symm ▸ k394_6
  · exact hv.symm ▸ k394_7
  · exact hv.symm ▸ k394_8
  · exact hv.symm ▸ k394_9
  · exact hv.symm ▸ k394_10
  · exact hv.symm ▸ k394_11
  · exact hv.symm ▸ k394_12
  · exact hv.symm ▸ k394_13
#print axioms close394
end AK3.Cost13.Batch
