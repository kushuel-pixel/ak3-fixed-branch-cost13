import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix511 : List Int := [1,6,6,-1,-1,-6]
private def w511_0 : List Int := [1,-6,-1,-1,-6,1,1,6,6,-1,-1,-6]
private theorem k511_0 : ClosedSkeleton12 w511_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_1 : List Int := [1,-6,1,1,-6,1,1,6,6,-1,-1,-6]
private theorem k511_1 : ClosedSkeleton12 w511_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_2 : List Int := [-6,-1,6,-1,6,1,1,6,6,-1,-1,-6]
private theorem k511_2 : ClosedSkeleton12 w511_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_2 28 (by decide +kernel))
private def w511_3 : List Int := [1,6,6,6,6,1,1,6,6,-1,-1,-6]
private theorem k511_3 : ClosedSkeleton12 w511_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w511_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_3 28 (by decide +kernel))
private def w511_4 : List Int := [-1,6,-1,-6,-1,-6,1,6,6,-1,-1,-6]
private theorem k511_4 : ClosedSkeleton12 w511_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_5 : List Int := [1,6,-1,6,-1,-6,1,6,6,-1,-1,-6]
private theorem k511_5 : ClosedSkeleton12 w511_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_6 : List Int := [-1,-6,-1,-6,1,-6,1,6,6,-1,-1,-6]
private theorem k511_6 : ClosedSkeleton12 w511_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_7 : List Int := [-6,1,6,6,1,-6,1,6,6,-1,-1,-6]
private theorem k511_7 : ClosedSkeleton12 w511_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w511_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_7 28 (by decide +kernel))
private def w511_8 : List Int := [-6,-6,-1,-1,-6,-6,1,6,6,-1,-1,-6]
private theorem k511_8 : ClosedSkeleton12 w511_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_9 : List Int := [6,-1,-6,-6,-1,6,1,6,6,-1,-1,-6]
private theorem k511_9 : ClosedSkeleton12 w511_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w511_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_9 28 (by decide +kernel))
private def w511_10 : List Int := [6,-1,6,6,-1,6,1,6,6,-1,-1,-6]
private theorem k511_10 : ClosedSkeleton12 w511_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w511_11 : List Int := [6,1,1,1,1,6,1,6,6,-1,-1,-6]
private theorem k511_11 : ClosedSkeleton12 w511_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w511_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w511_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w511_11 28 (by decide +kernel))
private def w511_12 : List Int := [-1,-6,1,-6,1,6,1,6,6,-1,-1,-6]
private theorem k511_12 : ClosedSkeleton12 w511_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket511 : List (List Int) := [w511_0,w511_1,w511_2,w511_3,w511_4,w511_5,w511_6,w511_7,w511_8,w511_9,w511_10,w511_11,w511_12]
private theorem cov511 : dfaShardWords suffix511 6 = bucket511 := by decide +kernel
theorem close511 (v : List Int) (hv : v ∈ dfaShardWords suffix511 6) : ClosedSkeleton12 v := by
  rw [cov511] at hv
  simp only [bucket511,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k511_0
  · exact hv.symm ▸ k511_1
  · exact hv.symm ▸ k511_2
  · exact hv.symm ▸ k511_3
  · exact hv.symm ▸ k511_4
  · exact hv.symm ▸ k511_5
  · exact hv.symm ▸ k511_6
  · exact hv.symm ▸ k511_7
  · exact hv.symm ▸ k511_8
  · exact hv.symm ▸ k511_9
  · exact hv.symm ▸ k511_10
  · exact hv.symm ▸ k511_11
  · exact hv.symm ▸ k511_12
#print axioms close511
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix512 : List Int := [6,6,6,-1,-1,-6]
private def w512_0 : List Int := [-1,6,-1,-1,-1,-1,6,6,6,-1,-1,-6]
private theorem k512_0 : ClosedSkeleton12 w512_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_1 : List Int := [-6,-6,-6,-1,6,-1,6,6,6,-1,-1,-6]
private theorem k512_1 : ClosedSkeleton12 w512_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w512_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_1 28 (by decide +kernel))
private def w512_2 : List Int := [6,6,6,-1,6,-1,6,6,6,-1,-1,-6]
private theorem k512_2 : ClosedSkeleton12 w512_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_3 : List Int := [6,6,-1,-6,1,1,6,6,6,-1,-1,-6]
private theorem k512_3 : ClosedSkeleton12 w512_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_4 : List Int := [1,1,6,1,-6,1,6,6,6,-1,-1,-6]
private theorem k512_4 : ClosedSkeleton12 w512_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_5 : List Int := [-1,6,1,-6,-6,1,6,6,6,-1,-1,-6]
private theorem k512_5 : ClosedSkeleton12 w512_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_6 : List Int := [1,1,6,1,6,1,6,6,6,-1,-1,-6]
private theorem k512_6 : ClosedSkeleton12 w512_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w512_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_6 28 (by decide +kernel))
private def w512_7 : List Int := [-1,6,1,6,6,1,6,6,6,-1,-1,-6]
private theorem k512_7 : ClosedSkeleton12 w512_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w512_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_7 28 (by decide +kernel))
private def w512_8 : List Int := [-6,-1,-1,-6,-1,6,6,6,6,-1,-1,-6]
private theorem k512_8 : ClosedSkeleton12 w512_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_9 : List Int := [6,-1,-1,-6,1,6,6,6,6,-1,-1,-6]
private theorem k512_9 : ClosedSkeleton12 w512_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w512_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w512_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w512_9 28 (by decide +kernel))
private def w512_10 : List Int := [1,6,1,1,6,6,6,6,6,-1,-1,-6]
private theorem k512_10 : ClosedSkeleton12 w512_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w512_11 : List Int := [6,1,6,1,6,6,6,6,6,-1,-1,-6]
private theorem k512_11 : ClosedSkeleton12 w512_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket512 : List (List Int) := [w512_0,w512_1,w512_2,w512_3,w512_4,w512_5,w512_6,w512_7,w512_8,w512_9,w512_10,w512_11]
private theorem cov512 : dfaShardWords suffix512 6 = bucket512 := by decide +kernel
theorem close512 (v : List Int) (hv : v ∈ dfaShardWords suffix512 6) : ClosedSkeleton12 v := by
  rw [cov512] at hv
  simp only [bucket512,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k512_0
  · exact hv.symm ▸ k512_1
  · exact hv.symm ▸ k512_2
  · exact hv.symm ▸ k512_3
  · exact hv.symm ▸ k512_4
  · exact hv.symm ▸ k512_5
  · exact hv.symm ▸ k512_6
  · exact hv.symm ▸ k512_7
  · exact hv.symm ▸ k512_8
  · exact hv.symm ▸ k512_9
  · exact hv.symm ▸ k512_10
  · exact hv.symm ▸ k512_11
#print axioms close512
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix513 : List Int := [-1,-1,-1,-6,-1,-6]
private def w513_0 : List Int := [-6,-1,6,6,-1,-1,-1,-1,-1,-6,-1,-6]
private theorem k513_0 : ClosedSkeleton12 w513_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_1 : List Int := [1,-6,-6,-1,-6,-1,-1,-1,-1,-6,-1,-6]
private theorem k513_1 : ClosedSkeleton12 w513_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_2 : List Int := [-6,-1,-6,-1,-1,-6,-1,-1,-1,-6,-1,-6]
private theorem k513_2 : ClosedSkeleton12 w513_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_2 28 (by decide +kernel))
private def w513_3 : List Int := [6,6,-1,-6,1,-6,-1,-1,-1,-6,-1,-6]
private theorem k513_3 : ClosedSkeleton12 w513_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_4 : List Int := [1,1,6,1,-6,-6,-1,-1,-1,-6,-1,-6]
private theorem k513_4 : ClosedSkeleton12 w513_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_5 : List Int := [-1,6,1,-6,-6,-6,-1,-1,-1,-6,-1,-6]
private theorem k513_5 : ClosedSkeleton12 w513_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_5 28 (by decide +kernel))
private def w513_6 : List Int := [-6,-1,-6,-1,-1,6,-1,-1,-1,-6,-1,-6]
private theorem k513_6 : ClosedSkeleton12 w513_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_7 : List Int := [6,6,-1,-6,1,6,-1,-1,-1,-6,-1,-6]
private theorem k513_7 : ClosedSkeleton12 w513_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w513_8 : List Int := [1,1,6,1,6,6,-1,-1,-1,-6,-1,-6]
private theorem k513_8 : ClosedSkeleton12 w513_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w513_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w513_8 28 (by decide +kernel))
private def w513_9 : List Int := [-1,6,1,6,6,6,-1,-1,-1,-6,-1,-6]
private theorem k513_9 : ClosedSkeleton12 w513_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket513 : List (List Int) := [w513_0,w513_1,w513_2,w513_3,w513_4,w513_5,w513_6,w513_7,w513_8,w513_9]
private theorem cov513 : dfaShardWords suffix513 6 = bucket513 := by decide +kernel
theorem close513 (v : List Int) (hv : v ∈ dfaShardWords suffix513 6) : ClosedSkeleton12 v := by
  rw [cov513] at hv
  simp only [bucket513,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k513_0
  · exact hv.symm ▸ k513_1
  · exact hv.symm ▸ k513_2
  · exact hv.symm ▸ k513_3
  · exact hv.symm ▸ k513_4
  · exact hv.symm ▸ k513_5
  · exact hv.symm ▸ k513_6
  · exact hv.symm ▸ k513_7
  · exact hv.symm ▸ k513_8
  · exact hv.symm ▸ k513_9
#print axioms close513
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix514 : List Int := [-6,-1,-1,-6,-1,-6]
private def w514_0 : List Int := [6,6,-1,-1,-1,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_0 : ClosedSkeleton12 w514_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_1 : List Int := [-1,6,6,-1,-1,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_1 : ClosedSkeleton12 w514_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_2 : List Int := [-6,-1,6,1,-6,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_2 : ClosedSkeleton12 w514_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w514_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w514_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w514_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_2 28 (by decide +kernel))
private def w514_3 : List Int := [6,-1,-6,1,6,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_3 : ClosedSkeleton12 w514_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_4 : List Int := [6,-1,6,1,6,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_4 : ClosedSkeleton12 w514_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w514_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_4 28 (by decide +kernel))
private def w514_5 : List Int := [-1,-1,-1,6,6,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_5 : ClosedSkeleton12 w514_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_6 : List Int := [1,1,1,6,6,-1,-6,-1,-1,-6,-1,-6]
private theorem k514_6 : ClosedSkeleton12 w514_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_7 : List Int := [-1,6,6,1,1,1,-6,-1,-1,-6,-1,-6]
private theorem k514_7 : ClosedSkeleton12 w514_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_8 : List Int := [-6,-6,-6,-6,1,1,-6,-1,-1,-6,-1,-6]
private theorem k514_8 : ClosedSkeleton12 w514_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_9 : List Int := [-6,1,6,-1,-6,1,-6,-1,-1,-6,-1,-6]
private theorem k514_9 : ClosedSkeleton12 w514_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w514_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_9 28 (by decide +kernel))
private def w514_10 : List Int := [-6,1,6,1,-6,1,-6,-1,-1,-6,-1,-6]
private theorem k514_10 : ClosedSkeleton12 w514_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_11 : List Int := [6,1,-6,-1,6,1,-6,-1,-1,-6,-1,-6]
private theorem k514_11 : ClosedSkeleton12 w514_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_12 : List Int := [-1,-6,1,6,-1,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_12 : ClosedSkeleton12 w514_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w514_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_12 28 (by decide +kernel))
private def w514_13 : List Int := [-6,-6,-6,1,1,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_13 : ClosedSkeleton12 w514_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_14 : List Int := [6,6,6,1,1,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_14 : ClosedSkeleton12 w514_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_15 : List Int := [1,-6,-1,6,1,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_15 : ClosedSkeleton12 w514_15 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w514_15 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w514_15 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_15 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w514_15 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w514_15 28 (by decide +kernel))
private def w514_16 : List Int := [1,-6,1,6,1,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_16 : ClosedSkeleton12 w514_16 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_17 : List Int := [-6,1,1,-6,-6,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_17 : ClosedSkeleton12 w514_17 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w514_18 : List Int := [1,1,-6,-6,-6,-6,-6,-1,-1,-6,-1,-6]
private theorem k514_18 : ClosedSkeleton12 w514_18 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket514 : List (List Int) := [w514_0,w514_1,w514_2,w514_3,w514_4,w514_5,w514_6,w514_7,w514_8,w514_9,w514_10,w514_11,w514_12,w514_13,w514_14,w514_15,w514_16,w514_17,w514_18]
private theorem cov514 : dfaShardWords suffix514 6 = bucket514 := by decide +kernel
theorem close514 (v : List Int) (hv : v ∈ dfaShardWords suffix514 6) : ClosedSkeleton12 v := by
  rw [cov514] at hv
  simp only [bucket514,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k514_0
  · exact hv.symm ▸ k514_1
  · exact hv.symm ▸ k514_2
  · exact hv.symm ▸ k514_3
  · exact hv.symm ▸ k514_4
  · exact hv.symm ▸ k514_5
  · exact hv.symm ▸ k514_6
  · exact hv.symm ▸ k514_7
  · exact hv.symm ▸ k514_8
  · exact hv.symm ▸ k514_9
  · exact hv.symm ▸ k514_10
  · exact hv.symm ▸ k514_11
  · exact hv.symm ▸ k514_12
  · exact hv.symm ▸ k514_13
  · exact hv.symm ▸ k514_14
  · exact hv.symm ▸ k514_15
  · exact hv.symm ▸ k514_16
  · exact hv.symm ▸ k514_17
  · exact hv.symm ▸ k514_18
#print axioms close514
end AK3.Cost13.Batch
