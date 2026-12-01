import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix793 : List Int := [-6,1,1,6,-1,6]
private def w793_0 : List Int := [-1,-1,-6,-6,-1,-1,-6,1,1,6,-1,6]
private theorem k793_0 : ClosedSkeleton12 w793_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_1 : List Int := [-6,1,-6,-1,-6,-1,-6,1,1,6,-1,6]
private theorem k793_1 : ClosedSkeleton12 w793_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_2 : List Int := [6,1,-6,1,-6,-1,-6,1,1,6,-1,6]
private theorem k793_2 : ClosedSkeleton12 w793_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_3 : List Int := [-6,-1,-6,-1,6,-1,-6,1,1,6,-1,6]
private theorem k793_3 : ClosedSkeleton12 w793_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w793_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_3 28 (by decide +kernel))
private def w793_4 : List Int := [-1,6,1,1,6,-1,-6,1,1,6,-1,6]
private theorem k793_4 : ClosedSkeleton12 w793_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_5 : List Int := [1,-6,-1,-1,-6,1,-6,1,1,6,-1,6]
private theorem k793_5 : ClosedSkeleton12 w793_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_6 : List Int := [1,-6,1,1,-6,1,-6,1,1,6,-1,6]
private theorem k793_6 : ClosedSkeleton12 w793_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_7 : List Int := [-6,-1,6,-1,6,1,-6,1,1,6,-1,6]
private theorem k793_7 : ClosedSkeleton12 w793_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_8 : List Int := [1,6,6,6,6,1,-6,1,1,6,-1,6]
private theorem k793_8 : ClosedSkeleton12 w793_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_9 : List Int := [-1,6,-1,-6,-1,-6,-6,1,1,6,-1,6]
private theorem k793_9 : ClosedSkeleton12 w793_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w793_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w793_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w793_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w793_9 28 (by decide +kernel))
private def w793_10 : List Int := [1,6,-1,6,-1,-6,-6,1,1,6,-1,6]
private theorem k793_10 : ClosedSkeleton12 w793_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_11 : List Int := [-1,-6,-1,-6,1,-6,-6,1,1,6,-1,6]
private theorem k793_11 : ClosedSkeleton12 w793_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_12 : List Int := [-6,1,6,6,1,-6,-6,1,1,6,-1,6]
private theorem k793_12 : ClosedSkeleton12 w793_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w793_13 : List Int := [-6,-6,-1,-1,-6,-6,-6,1,1,6,-1,6]
private theorem k793_13 : ClosedSkeleton12 w793_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket793 : List (List Int) := [w793_0,w793_1,w793_2,w793_3,w793_4,w793_5,w793_6,w793_7,w793_8,w793_9,w793_10,w793_11,w793_12,w793_13]
private theorem cov793 : dfaShardWords suffix793 6 = bucket793 := by decide +kernel
theorem close793 (v : List Int) (hv : v ∈ dfaShardWords suffix793 6) : ClosedSkeleton12 v := by
  rw [cov793] at hv
  simp only [bucket793,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k793_0
  · exact hv.symm ▸ k793_1
  · exact hv.symm ▸ k793_2
  · exact hv.symm ▸ k793_3
  · exact hv.symm ▸ k793_4
  · exact hv.symm ▸ k793_5
  · exact hv.symm ▸ k793_6
  · exact hv.symm ▸ k793_7
  · exact hv.symm ▸ k793_8
  · exact hv.symm ▸ k793_9
  · exact hv.symm ▸ k793_10
  · exact hv.symm ▸ k793_11
  · exact hv.symm ▸ k793_12
  · exact hv.symm ▸ k793_13
#print axioms close793
end AK3.Cost13.Batch
