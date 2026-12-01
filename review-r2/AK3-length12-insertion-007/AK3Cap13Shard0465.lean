import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix465 : List Int := [-1,6,-1,6,6,1]
private def w465_0 : List Int := [-6,-6,-1,-1,-1,-1,-1,6,-1,6,6,1]
private theorem k465_0 : ClosedSkeleton12 w465_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w465_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_0 28 (by decide +kernel))
private def w465_1 : List Int := [-1,-6,-1,-1,-6,-1,-1,6,-1,6,6,1]
private theorem k465_1 : ClosedSkeleton12 w465_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_2 : List Int := [-1,-1,-1,-6,-6,-1,-1,6,-1,6,6,1]
private theorem k465_2 : ClosedSkeleton12 w465_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_2 28 (by decide +kernel))
private def w465_3 : List Int := [1,1,1,-6,-6,-1,-1,6,-1,6,6,1]
private theorem k465_3 : ClosedSkeleton12 w465_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_3 28 (by decide +kernel))
private def w465_4 : List Int := [-6,-1,6,1,6,-1,-1,6,-1,6,6,1]
private theorem k465_4 : ClosedSkeleton12 w465_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_5 : List Int := [6,-1,-1,-1,-1,-6,-1,6,-1,6,6,1]
private theorem k465_5 : ClosedSkeleton12 w465_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_6 : List Int := [-1,-6,1,-6,-1,-6,-1,6,-1,6,6,1]
private theorem k465_6 : ClosedSkeleton12 w465_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_6 28 (by decide +kernel))
private def w465_7 : List Int := [1,6,1,-6,1,-6,-1,6,-1,6,6,1]
private theorem k465_7 : ClosedSkeleton12 w465_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_8 : List Int := [-6,-6,1,1,-6,-6,-1,6,-1,6,6,1]
private theorem k465_8 : ClosedSkeleton12 w465_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_9 : List Int := [6,1,1,-6,-6,-6,-1,6,-1,6,6,1]
private theorem k465_9 : ClosedSkeleton12 w465_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_10 : List Int := [6,-1,-1,-1,-1,6,-1,6,-1,6,6,1]
private theorem k465_10 : ClosedSkeleton12 w465_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_11 : List Int := [-1,-6,1,-6,-1,6,-1,6,-1,6,6,1]
private theorem k465_11 : ClosedSkeleton12 w465_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_12 : List Int := [1,6,1,-6,1,6,-1,6,-1,6,6,1]
private theorem k465_12 : ClosedSkeleton12 w465_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_13 : List Int := [-6,-6,1,1,6,6,-1,6,-1,6,6,1]
private theorem k465_13 : ClosedSkeleton12 w465_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w465_14 : List Int := [6,1,1,6,6,6,-1,6,-1,6,6,1]
private theorem k465_14 : ClosedSkeleton12 w465_14 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w465_14 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_14 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_14 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w465_14 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w465_14 28 (by decide +kernel))
def bucket465 : List (List Int) := [w465_0,w465_1,w465_2,w465_3,w465_4,w465_5,w465_6,w465_7,w465_8,w465_9,w465_10,w465_11,w465_12,w465_13,w465_14]
private theorem cov465 : dfaShardWords suffix465 6 = bucket465 := by decide +kernel
theorem close465 (v : List Int) (hv : v ∈ dfaShardWords suffix465 6) : ClosedSkeleton12 v := by
  rw [cov465] at hv
  simp only [bucket465,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k465_0
  · exact hv.symm ▸ k465_1
  · exact hv.symm ▸ k465_2
  · exact hv.symm ▸ k465_3
  · exact hv.symm ▸ k465_4
  · exact hv.symm ▸ k465_5
  · exact hv.symm ▸ k465_6
  · exact hv.symm ▸ k465_7
  · exact hv.symm ▸ k465_8
  · exact hv.symm ▸ k465_9
  · exact hv.symm ▸ k465_10
  · exact hv.symm ▸ k465_11
  · exact hv.symm ▸ k465_12
  · exact hv.symm ▸ k465_13
  · exact hv.symm ▸ k465_14
#print axioms close465
end AK3.Cost13.Batch
