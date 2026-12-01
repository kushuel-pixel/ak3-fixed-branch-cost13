import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix79 : List Int := [1,6,6,6,-1,-1]
private def w79_0 : List Int := [1,1,1,1,1,1,1,6,6,6,-1,-1]
private theorem k79_0 : ClosedSkeleton12 w79_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w79_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w79_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_0 28 (by decide +kernel))
private def w79_1 : List Int := [6,6,-1,-6,-6,1,1,6,6,6,-1,-1]
private theorem k79_1 : ClosedSkeleton12 w79_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w79_2 : List Int := [1,6,1,-6,-1,-6,1,6,6,6,-1,-1]
private theorem k79_2 : ClosedSkeleton12 w79_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w79_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_2 28 (by decide +kernel))
private def w79_3 : List Int := [6,-1,-6,-6,1,-6,1,6,6,6,-1,-1]
private theorem k79_3 : ClosedSkeleton12 w79_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w79_4 : List Int := [6,-1,6,6,1,-6,1,6,6,6,-1,-1]
private theorem k79_4 : ClosedSkeleton12 w79_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w79_5 : List Int := [-1,6,6,1,-6,-6,1,6,6,6,-1,-1]
private theorem k79_5 : ClosedSkeleton12 w79_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w79_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w79_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w79_5 28 (by decide +kernel))
private def w79_6 : List Int := [-6,-6,-6,-6,-6,-6,1,6,6,6,-1,-1]
private theorem k79_6 : ClosedSkeleton12 w79_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w79_7 : List Int := [1,1,-6,-1,-1,6,1,6,6,6,-1,-1]
private theorem k79_7 : ClosedSkeleton12 w79_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w79_8 : List Int := [6,6,6,6,6,6,1,6,6,6,-1,-1]
private theorem k79_8 : ClosedSkeleton12 w79_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket79 : List (List Int) := [w79_0,w79_1,w79_2,w79_3,w79_4,w79_5,w79_6,w79_7,w79_8]
private theorem cov79 : dfaShardWords suffix79 6 = bucket79 := by decide +kernel
theorem close79 (v : List Int) (hv : v ∈ dfaShardWords suffix79 6) : ClosedSkeleton12 v := by
  rw [cov79] at hv
  simp only [bucket79,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k79_0
  · exact hv.symm ▸ k79_1
  · exact hv.symm ▸ k79_2
  · exact hv.symm ▸ k79_3
  · exact hv.symm ▸ k79_4
  · exact hv.symm ▸ k79_5
  · exact hv.symm ▸ k79_6
  · exact hv.symm ▸ k79_7
  · exact hv.symm ▸ k79_8
#print axioms close79
end AK3.Cost13.Batch
