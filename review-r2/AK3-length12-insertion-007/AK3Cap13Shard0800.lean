import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix800 : List Int := [6,6,1,6,-1,6]
private def w800_0 : List Int := [1,6,1,-6,-1,-1,6,6,1,6,-1,6]
private theorem k800_0 : ClosedSkeleton12 w800_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w800_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_0 28 (by decide +kernel))
private def w800_1 : List Int := [-1,6,6,1,-6,-1,6,6,1,6,-1,6]
private theorem k800_1 : ClosedSkeleton12 w800_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w800_2 : List Int := [-6,-6,-6,-6,-6,-1,6,6,1,6,-1,6]
private theorem k800_2 : ClosedSkeleton12 w800_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w800_3 : List Int := [6,1,1,1,1,1,6,6,1,6,-1,6]
private theorem k800_3 : ClosedSkeleton12 w800_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w800_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w800_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w800_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w800_3 28 (by decide +kernel))
private def w800_4 : List Int := [-1,-6,1,-6,1,1,6,6,1,6,-1,6]
private theorem k800_4 : ClosedSkeleton12 w800_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w800_5 : List Int := [1,-6,-6,1,-6,1,6,6,1,6,-1,6]
private theorem k800_5 : ClosedSkeleton12 w800_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w800_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w800_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_5 28 (by decide +kernel))
private def w800_6 : List Int := [-1,-1,-1,6,-1,6,6,6,1,6,-1,6]
private theorem k800_6 : ClosedSkeleton12 w800_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w800_7 : List Int := [1,1,1,6,-1,6,6,6,1,6,-1,6]
private theorem k800_7 : ClosedSkeleton12 w800_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w800_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w800_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w800_7 28 (by decide +kernel))
private def w800_8 : List Int := [6,-1,6,6,6,6,6,6,1,6,-1,6]
private theorem k800_8 : ClosedSkeleton12 w800_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket800 : List (List Int) := [w800_0,w800_1,w800_2,w800_3,w800_4,w800_5,w800_6,w800_7,w800_8]
private theorem cov800 : dfaShardWords suffix800 6 = bucket800 := by decide +kernel
theorem close800 (v : List Int) (hv : v ∈ dfaShardWords suffix800 6) : ClosedSkeleton12 v := by
  rw [cov800] at hv
  simp only [bucket800,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k800_0
  · exact hv.symm ▸ k800_1
  · exact hv.symm ▸ k800_2
  · exact hv.symm ▸ k800_3
  · exact hv.symm ▸ k800_4
  · exact hv.symm ▸ k800_5
  · exact hv.symm ▸ k800_6
  · exact hv.symm ▸ k800_7
  · exact hv.symm ▸ k800_8
#print axioms close800
end AK3.Cost13.Batch
