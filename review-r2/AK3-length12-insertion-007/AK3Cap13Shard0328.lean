import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix328 : List Int := [1,-6,-1,-1,-6,1]
private def w328_0 : List Int := [6,1,-6,1,1,1,1,-6,-1,-1,-6,1]
private theorem k328_0 : ClosedSkeleton12 w328_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w328_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w328_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_0 28 (by decide +kernel))
private def w328_1 : List Int := [1,1,-6,-1,-6,1,1,-6,-1,-1,-6,1]
private theorem k328_1 : ClosedSkeleton12 w328_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w328_2 : List Int := [-1,-6,-1,6,6,1,1,-6,-1,-1,-6,1]
private theorem k328_2 : ClosedSkeleton12 w328_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w328_3 : List Int := [6,1,1,-6,-1,-6,1,-6,-1,-1,-6,1]
private theorem k328_3 : ClosedSkeleton12 w328_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w328_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w328_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_3 28 (by decide +kernel))
private def w328_4 : List Int := [6,1,1,6,-1,-6,1,-6,-1,-1,-6,1]
private theorem k328_4 : ClosedSkeleton12 w328_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w328_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w328_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w328_4 28 (by decide +kernel))
private def w328_5 : List Int := [6,6,6,6,1,-6,1,-6,-1,-1,-6,1]
private theorem k328_5 : ClosedSkeleton12 w328_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w328_6 : List Int := [1,6,-1,-1,-6,-6,1,-6,-1,-1,-6,1]
private theorem k328_6 : ClosedSkeleton12 w328_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w328_7 : List Int := [1,-6,-6,-1,-1,6,1,-6,-1,-1,-6,1]
private theorem k328_7 : ClosedSkeleton12 w328_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w328_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w328_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w328_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w328_7 28 (by decide +kernel))
private def w328_8 : List Int := [-1,-1,-6,-6,1,6,1,-6,-1,-1,-6,1]
private theorem k328_8 : ClosedSkeleton12 w328_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w328_9 : List Int := [6,-1,-6,-1,6,6,1,-6,-1,-1,-6,1]
private theorem k328_9 : ClosedSkeleton12 w328_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w328_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w328_9 28 (by decide +kernel))
private def w328_10 : List Int := [6,-1,6,-1,6,6,1,-6,-1,-1,-6,1]
private theorem k328_10 : ClosedSkeleton12 w328_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket328 : List (List Int) := [w328_0,w328_1,w328_2,w328_3,w328_4,w328_5,w328_6,w328_7,w328_8,w328_9,w328_10]
private theorem cov328 : dfaShardWords suffix328 6 = bucket328 := by decide +kernel
theorem close328 (v : List Int) (hv : v ∈ dfaShardWords suffix328 6) : ClosedSkeleton12 v := by
  rw [cov328] at hv
  simp only [bucket328,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k328_0
  · exact hv.symm ▸ k328_1
  · exact hv.symm ▸ k328_2
  · exact hv.symm ▸ k328_3
  · exact hv.symm ▸ k328_4
  · exact hv.symm ▸ k328_5
  · exact hv.symm ▸ k328_6
  · exact hv.symm ▸ k328_7
  · exact hv.symm ▸ k328_8
  · exact hv.symm ▸ k328_9
  · exact hv.symm ▸ k328_10
#print axioms close328
end AK3.Cost13.Batch
