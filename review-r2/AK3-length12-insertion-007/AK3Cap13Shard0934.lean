import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix934 : List Int := [1,-6,-6,1,6,6]
private def w934_0 : List Int := [6,1,-6,1,1,1,1,-6,-6,1,6,6]
private theorem k934_0 : ClosedSkeleton12 w934_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w934_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_0 28 (by decide +kernel))
private def w934_1 : List Int := [1,1,-6,-1,-6,1,1,-6,-6,1,6,6]
private theorem k934_1 : ClosedSkeleton12 w934_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_2 : List Int := [-1,-6,-1,6,6,1,1,-6,-6,1,6,6]
private theorem k934_2 : ClosedSkeleton12 w934_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_3 : List Int := [6,1,1,-6,-1,-6,1,-6,-6,1,6,6]
private theorem k934_3 : ClosedSkeleton12 w934_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_4 : List Int := [6,1,1,6,-1,-6,1,-6,-6,1,6,6]
private theorem k934_4 : ClosedSkeleton12 w934_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_5 : List Int := [6,6,6,6,1,-6,1,-6,-6,1,6,6]
private theorem k934_5 : ClosedSkeleton12 w934_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_6 : List Int := [1,6,-1,-1,-6,-6,1,-6,-6,1,6,6]
private theorem k934_6 : ClosedSkeleton12 w934_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_7 : List Int := [1,-6,-6,-1,-1,6,1,-6,-6,1,6,6]
private theorem k934_7 : ClosedSkeleton12 w934_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w934_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w934_7 28 (by decide +kernel))
private def w934_8 : List Int := [-1,-1,-6,-6,1,6,1,-6,-6,1,6,6]
private theorem k934_8 : ClosedSkeleton12 w934_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_9 : List Int := [6,-1,-6,-1,6,6,1,-6,-6,1,6,6]
private theorem k934_9 : ClosedSkeleton12 w934_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w934_10 : List Int := [6,-1,6,-1,6,6,1,-6,-6,1,6,6]
private theorem k934_10 : ClosedSkeleton12 w934_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket934 : List (List Int) := [w934_0,w934_1,w934_2,w934_3,w934_4,w934_5,w934_6,w934_7,w934_8,w934_9,w934_10]
private theorem cov934 : dfaShardWords suffix934 6 = bucket934 := by decide +kernel
theorem close934 (v : List Int) (hv : v ∈ dfaShardWords suffix934 6) : ClosedSkeleton12 v := by
  rw [cov934] at hv
  simp only [bucket934,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k934_0
  · exact hv.symm ▸ k934_1
  · exact hv.symm ▸ k934_2
  · exact hv.symm ▸ k934_3
  · exact hv.symm ▸ k934_4
  · exact hv.symm ▸ k934_5
  · exact hv.symm ▸ k934_6
  · exact hv.symm ▸ k934_7
  · exact hv.symm ▸ k934_8
  · exact hv.symm ▸ k934_9
  · exact hv.symm ▸ k934_10
#print axioms close934
end AK3.Cost13.Batch
