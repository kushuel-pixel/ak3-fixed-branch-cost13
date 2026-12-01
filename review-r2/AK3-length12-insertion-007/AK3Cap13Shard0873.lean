import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix873 : List Int := [1,1,1,6,1,6]
private def w873_0 : List Int := [1,6,1,6,1,1,1,1,1,6,1,6]
private theorem k873_0 : ClosedSkeleton12 w873_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_1 : List Int := [6,1,6,6,1,1,1,1,1,6,1,6]
private theorem k873_1 : ClosedSkeleton12 w873_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w873_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_1 28 (by decide +kernel))
private def w873_2 : List Int := [-1,-6,-6,-1,-6,1,1,1,1,6,1,6]
private theorem k873_2 : ClosedSkeleton12 w873_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_3 : List Int := [1,-6,-6,-1,6,1,1,1,1,6,1,6]
private theorem k873_3 : ClosedSkeleton12 w873_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_4 : List Int := [-1,-1,-1,-6,1,-6,1,1,1,6,1,6]
private theorem k873_4 : ClosedSkeleton12 w873_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_5 : List Int := [1,1,1,-6,1,-6,1,1,1,6,1,6]
private theorem k873_5 : ClosedSkeleton12 w873_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_6 : List Int := [-6,1,-6,-6,-6,-6,1,1,1,6,1,6]
private theorem k873_6 : ClosedSkeleton12 w873_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_7 : List Int := [-6,1,6,-1,-1,6,1,1,1,6,1,6]
private theorem k873_7 : ClosedSkeleton12 w873_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w873_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w873_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w873_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_7 28 (by decide +kernel))
private def w873_8 : List Int := [6,6,1,6,-1,6,1,1,1,6,1,6]
private theorem k873_8 : ClosedSkeleton12 w873_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w873_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w873_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w873_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w873_8 28 (by decide +kernel))
private def w873_9 : List Int := [-6,1,6,1,1,6,1,1,1,6,1,6]
private theorem k873_9 : ClosedSkeleton12 w873_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_10 : List Int := [6,6,1,6,1,6,1,1,1,6,1,6]
private theorem k873_10 : ClosedSkeleton12 w873_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w873_11 : List Int := [1,1,-6,-1,6,6,1,1,1,6,1,6]
private theorem k873_11 : ClosedSkeleton12 w873_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket873 : List (List Int) := [w873_0,w873_1,w873_2,w873_3,w873_4,w873_5,w873_6,w873_7,w873_8,w873_9,w873_10,w873_11]
private theorem cov873 : dfaShardWords suffix873 6 = bucket873 := by decide +kernel
theorem close873 (v : List Int) (hv : v ∈ dfaShardWords suffix873 6) : ClosedSkeleton12 v := by
  rw [cov873] at hv
  simp only [bucket873,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k873_0
  · exact hv.symm ▸ k873_1
  · exact hv.symm ▸ k873_2
  · exact hv.symm ▸ k873_3
  · exact hv.symm ▸ k873_4
  · exact hv.symm ▸ k873_5
  · exact hv.symm ▸ k873_6
  · exact hv.symm ▸ k873_7
  · exact hv.symm ▸ k873_8
  · exact hv.symm ▸ k873_9
  · exact hv.symm ▸ k873_10
  · exact hv.symm ▸ k873_11
#print axioms close873
end AK3.Cost13.Batch
