import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix278 : List Int := [6,6,-1,-6,1,1]
private def w278_0 : List Int := [-1,-1,-6,-6,-1,-1,6,6,-1,-6,1,1]
private theorem k278_0 : ClosedSkeleton12 w278_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_1 : List Int := [-6,1,-6,-1,-6,-1,6,6,-1,-6,1,1]
private theorem k278_1 : ClosedSkeleton12 w278_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_2 : List Int := [6,1,-6,1,-6,-1,6,6,-1,-6,1,1]
private theorem k278_2 : ClosedSkeleton12 w278_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_3 : List Int := [-6,-1,-6,-1,6,-1,6,6,-1,-6,1,1]
private theorem k278_3 : ClosedSkeleton12 w278_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w278_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w278_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_3 28 (by decide +kernel))
private def w278_4 : List Int := [-1,6,1,1,6,-1,6,6,-1,-6,1,1]
private theorem k278_4 : ClosedSkeleton12 w278_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_5 : List Int := [1,-6,-1,-1,-6,1,6,6,-1,-6,1,1]
private theorem k278_5 : ClosedSkeleton12 w278_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_6 : List Int := [1,-6,1,1,-6,1,6,6,-1,-6,1,1]
private theorem k278_6 : ClosedSkeleton12 w278_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_7 : List Int := [-6,-1,6,-1,6,1,6,6,-1,-6,1,1]
private theorem k278_7 : ClosedSkeleton12 w278_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w278_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w278_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w278_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_7 28 (by decide +kernel))
private def w278_8 : List Int := [1,6,6,6,6,1,6,6,-1,-6,1,1]
private theorem k278_8 : ClosedSkeleton12 w278_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w278_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w278_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w278_8 28 (by decide +kernel))
private def w278_9 : List Int := [6,-1,-6,-6,-1,6,6,6,-1,-6,1,1]
private theorem k278_9 : ClosedSkeleton12 w278_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_10 : List Int := [6,-1,6,6,-1,6,6,6,-1,-6,1,1]
private theorem k278_10 : ClosedSkeleton12 w278_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w278_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w278_10 28 (by decide +kernel))
private def w278_11 : List Int := [6,1,1,1,1,6,6,6,-1,-6,1,1]
private theorem k278_11 : ClosedSkeleton12 w278_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w278_12 : List Int := [-1,-6,1,-6,1,6,6,6,-1,-6,1,1]
private theorem k278_12 : ClosedSkeleton12 w278_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket278 : List (List Int) := [w278_0,w278_1,w278_2,w278_3,w278_4,w278_5,w278_6,w278_7,w278_8,w278_9,w278_10,w278_11,w278_12]
private theorem cov278 : dfaShardWords suffix278 6 = bucket278 := by decide +kernel
theorem close278 (v : List Int) (hv : v ∈ dfaShardWords suffix278 6) : ClosedSkeleton12 v := by
  rw [cov278] at hv
  simp only [bucket278,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k278_0
  · exact hv.symm ▸ k278_1
  · exact hv.symm ▸ k278_2
  · exact hv.symm ▸ k278_3
  · exact hv.symm ▸ k278_4
  · exact hv.symm ▸ k278_5
  · exact hv.symm ▸ k278_6
  · exact hv.symm ▸ k278_7
  · exact hv.symm ▸ k278_8
  · exact hv.symm ▸ k278_9
  · exact hv.symm ▸ k278_10
  · exact hv.symm ▸ k278_11
  · exact hv.symm ▸ k278_12
#print axioms close278
end AK3.Cost13.Batch
