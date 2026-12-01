import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix480 : List Int := [1,1,6,6,6,1]
private def w480_0 : List Int := [-1,-6,1,6,1,1,1,1,6,6,6,1]
private theorem k480_0 : ClosedSkeleton12 w480_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_1 : List Int := [-1,-1,-6,-6,-6,1,1,1,6,6,6,1]
private theorem k480_1 : ClosedSkeleton12 w480_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_2 : List Int := [1,6,6,-1,6,1,1,1,6,6,6,1]
private theorem k480_2 : ClosedSkeleton12 w480_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_3 : List Int := [1,6,6,1,6,1,1,1,6,6,6,1]
private theorem k480_3 : ClosedSkeleton12 w480_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_4 : List Int := [-1,-1,6,6,6,1,1,1,6,6,6,1]
private theorem k480_4 : ClosedSkeleton12 w480_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_5 : List Int := [-1,6,-1,-1,-1,-6,1,1,6,6,6,1]
private theorem k480_5 : ClosedSkeleton12 w480_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w480_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w480_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w480_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w480_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w480_5 28 (by decide +kernel))
private def w480_6 : List Int := [-1,6,1,1,1,-6,1,1,6,6,6,1]
private theorem k480_6 : ClosedSkeleton12 w480_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_7 : List Int := [-1,-6,-1,-1,-1,6,1,1,6,6,6,1]
private theorem k480_7 : ClosedSkeleton12 w480_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_8 : List Int := [-1,-1,-1,-6,-1,6,1,1,6,6,6,1]
private theorem k480_8 : ClosedSkeleton12 w480_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_9 : List Int := [1,1,1,-6,-1,6,1,1,6,6,6,1]
private theorem k480_9 : ClosedSkeleton12 w480_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w480_10 : List Int := [-1,-6,1,1,1,6,1,1,6,6,6,1]
private theorem k480_10 : ClosedSkeleton12 w480_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w480_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w480_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w480_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w480_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w480_10 28 (by decide +kernel))
private def w480_11 : List Int := [-6,-1,6,6,6,6,1,1,6,6,6,1]
private theorem k480_11 : ClosedSkeleton12 w480_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket480 : List (List Int) := [w480_0,w480_1,w480_2,w480_3,w480_4,w480_5,w480_6,w480_7,w480_8,w480_9,w480_10,w480_11]
private theorem cov480 : dfaShardWords suffix480 6 = bucket480 := by decide +kernel
theorem close480 (v : List Int) (hv : v ∈ dfaShardWords suffix480 6) : ClosedSkeleton12 v := by
  rw [cov480] at hv
  simp only [bucket480,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k480_0
  · exact hv.symm ▸ k480_1
  · exact hv.symm ▸ k480_2
  · exact hv.symm ▸ k480_3
  · exact hv.symm ▸ k480_4
  · exact hv.symm ▸ k480_5
  · exact hv.symm ▸ k480_6
  · exact hv.symm ▸ k480_7
  · exact hv.symm ▸ k480_8
  · exact hv.symm ▸ k480_9
  · exact hv.symm ▸ k480_10
  · exact hv.symm ▸ k480_11
#print axioms close480
end AK3.Cost13.Batch
