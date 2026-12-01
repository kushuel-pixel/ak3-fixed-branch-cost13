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
