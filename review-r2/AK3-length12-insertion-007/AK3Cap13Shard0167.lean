import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix167 : List Int := [-6,-6,-1,-1,6,-1]
private def w167_0 : List Int := [1,1,6,-1,-1,-1,-6,-6,-1,-1,6,-1]
private theorem k167_0 : ClosedSkeleton12 w167_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w167_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_0 28 (by decide +kernel))
private def w167_1 : List Int := [1,6,-1,-6,-1,-1,-6,-6,-1,-1,6,-1]
private theorem k167_1 : ClosedSkeleton12 w167_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_1 28 (by decide +kernel))
private def w167_2 : List Int := [-1,-6,-6,1,-6,-1,-6,-6,-1,-1,6,-1]
private theorem k167_2 : ClosedSkeleton12 w167_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_3 : List Int := [-1,-6,-6,1,6,-1,-6,-6,-1,-1,6,-1]
private theorem k167_3 : ClosedSkeleton12 w167_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_4 : List Int := [1,1,6,1,1,1,-6,-6,-1,-1,6,-1]
private theorem k167_4 : ClosedSkeleton12 w167_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w167_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w167_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w167_4 28 (by decide +kernel))
private def w167_5 : List Int := [-1,6,1,-6,1,1,-6,-6,-1,-1,6,-1]
private theorem k167_5 : ClosedSkeleton12 w167_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_6 : List Int := [-1,6,1,6,1,1,-6,-6,-1,-1,6,-1]
private theorem k167_6 : ClosedSkeleton12 w167_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_7 : List Int := [1,-6,-6,-1,-6,1,-6,-6,-1,-1,6,-1]
private theorem k167_7 : ClosedSkeleton12 w167_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_8 : List Int := [-1,-6,-1,-1,-1,-6,-6,-6,-1,-1,6,-1]
private theorem k167_8 : ClosedSkeleton12 w167_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_9 : List Int := [-1,-1,-1,-6,-1,-6,-6,-6,-1,-1,6,-1]
private theorem k167_9 : ClosedSkeleton12 w167_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_10 : List Int := [1,1,1,-6,-1,-6,-6,-6,-1,-1,6,-1]
private theorem k167_10 : ClosedSkeleton12 w167_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_11 : List Int := [-1,-6,1,1,1,-6,-6,-6,-1,-1,6,-1]
private theorem k167_11 : ClosedSkeleton12 w167_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_12 : List Int := [-6,-6,-6,-1,-6,-6,-6,-6,-1,-1,6,-1]
private theorem k167_12 : ClosedSkeleton12 w167_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_13 : List Int := [6,6,6,-1,-6,-6,-6,-6,-1,-1,6,-1]
private theorem k167_13 : ClosedSkeleton12 w167_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w167_14 : List Int := [-6,-1,-6,-6,-6,-6,-6,-6,-1,-1,6,-1]
private theorem k167_14 : ClosedSkeleton12 w167_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket167 : List (List Int) := [w167_0,w167_1,w167_2,w167_3,w167_4,w167_5,w167_6,w167_7,w167_8,w167_9,w167_10,w167_11,w167_12,w167_13,w167_14]
private theorem cov167 : dfaShardWords suffix167 6 = bucket167 := by decide +kernel
theorem close167 (v : List Int) (hv : v ∈ dfaShardWords suffix167 6) : ClosedSkeleton12 v := by
  rw [cov167] at hv
  simp only [bucket167,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k167_0
  · exact hv.symm ▸ k167_1
  · exact hv.symm ▸ k167_2
  · exact hv.symm ▸ k167_3
  · exact hv.symm ▸ k167_4
  · exact hv.symm ▸ k167_5
  · exact hv.symm ▸ k167_6
  · exact hv.symm ▸ k167_7
  · exact hv.symm ▸ k167_8
  · exact hv.symm ▸ k167_9
  · exact hv.symm ▸ k167_10
  · exact hv.symm ▸ k167_11
  · exact hv.symm ▸ k167_12
  · exact hv.symm ▸ k167_13
  · exact hv.symm ▸ k167_14
#print axioms close167
end AK3.Cost13.Batch
