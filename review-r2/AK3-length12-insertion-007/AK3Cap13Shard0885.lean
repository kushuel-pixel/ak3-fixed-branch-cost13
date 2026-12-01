import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix885 : List Int := [1,1,6,6,1,6]
private def w885_0 : List Int := [-6,-1,-1,6,1,1,1,1,6,6,1,6]
private theorem k885_0 : ClosedSkeleton12 w885_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_1 : List Int := [6,1,-6,-1,-6,1,1,1,6,6,1,6]
private theorem k885_1 : ClosedSkeleton12 w885_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_2 : List Int := [6,6,1,-6,-6,1,1,1,6,6,1,6]
private theorem k885_2 : ClosedSkeleton12 w885_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_3 : List Int := [-1,-6,1,1,6,1,1,1,6,6,1,6]
private theorem k885_3 : ClosedSkeleton12 w885_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_4 : List Int := [1,6,1,6,-1,-6,1,1,6,6,1,6]
private theorem k885_4 : ClosedSkeleton12 w885_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_5 : List Int := [6,1,6,6,-1,-6,1,1,6,6,1,6]
private theorem k885_5 : ClosedSkeleton12 w885_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w885_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w885_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w885_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_5 28 (by decide +kernel))
private def w885_6 : List Int := [-1,6,-1,-6,1,-6,1,1,6,6,1,6]
private theorem k885_6 : ClosedSkeleton12 w885_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_7 : List Int := [1,6,-1,6,1,-6,1,1,6,6,1,6]
private theorem k885_7 : ClosedSkeleton12 w885_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w885_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_7 28 (by decide +kernel))
private def w885_8 : List Int := [6,6,-1,-1,-6,-6,1,1,6,6,1,6]
private theorem k885_8 : ClosedSkeleton12 w885_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_9 : List Int := [-1,6,6,-1,-6,-6,1,1,6,6,1,6]
private theorem k885_9 : ClosedSkeleton12 w885_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w885_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w885_9 28 (by decide +kernel))
private def w885_10 : List Int := [-6,1,1,1,1,6,1,1,6,6,1,6]
private theorem k885_10 : ClosedSkeleton12 w885_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w885_11 : List Int := [1,1,-6,1,1,6,1,1,6,6,1,6]
private theorem k885_11 : ClosedSkeleton12 w885_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket885 : List (List Int) := [w885_0,w885_1,w885_2,w885_3,w885_4,w885_5,w885_6,w885_7,w885_8,w885_9,w885_10,w885_11]
private theorem cov885 : dfaShardWords suffix885 6 = bucket885 := by decide +kernel
theorem close885 (v : List Int) (hv : v ∈ dfaShardWords suffix885 6) : ClosedSkeleton12 v := by
  rw [cov885] at hv
  simp only [bucket885,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k885_0
  · exact hv.symm ▸ k885_1
  · exact hv.symm ▸ k885_2
  · exact hv.symm ▸ k885_3
  · exact hv.symm ▸ k885_4
  · exact hv.symm ▸ k885_5
  · exact hv.symm ▸ k885_6
  · exact hv.symm ▸ k885_7
  · exact hv.symm ▸ k885_8
  · exact hv.symm ▸ k885_9
  · exact hv.symm ▸ k885_10
  · exact hv.symm ▸ k885_11
#print axioms close885
end AK3.Cost13.Batch
