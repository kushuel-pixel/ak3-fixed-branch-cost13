import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix948 : List Int := [-1,-6,-1,6,6,6]
private def w948_0 : List Int := [6,-1,-1,-1,-1,-1,-1,-6,-1,6,6,6]
private theorem k948_0 : ClosedSkeleton12 w948_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w948_0 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w948_0 28 gates3 roots3) links3 (by decide +kernel)))
private def w948_1 : List Int := [-1,-6,1,-6,-1,-1,-1,-6,-1,6,6,6]
private theorem k948_1 : ClosedSkeleton12 w948_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w948_2 : List Int := [-6,-6,1,1,-6,-1,-1,-6,-1,6,6,6]
private theorem k948_2 : ClosedSkeleton12 w948_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w948_3 : List Int := [6,1,1,-6,-6,-1,-1,-6,-1,6,6,6]
private theorem k948_3 : ClosedSkeleton12 w948_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w948_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_3 28 (by decide +kernel))
private def w948_4 : List Int := [-6,-6,1,1,6,-1,-1,-6,-1,6,6,6]
private theorem k948_4 : ClosedSkeleton12 w948_4 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w948_4 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_4 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_4 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_4 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w948_4 28 (by decide +kernel))
private def w948_5 : List Int := [6,1,1,6,6,-1,-1,-6,-1,6,6,6]
private theorem k948_5 : ClosedSkeleton12 w948_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w948_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w948_5 28 (by decide +kernel))
private def w948_6 : List Int := [-6,1,-6,-1,-1,6,-1,-6,-1,6,6,6]
private theorem k948_6 : ClosedSkeleton12 w948_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w948_7 : List Int := [6,6,1,-6,1,6,-1,-6,-1,6,6,6]
private theorem k948_7 : ClosedSkeleton12 w948_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w948_8 : List Int := [-1,-1,6,1,6,6,-1,-6,-1,6,6,6]
private theorem k948_8 : ClosedSkeleton12 w948_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket948 : List (List Int) := [w948_0,w948_1,w948_2,w948_3,w948_4,w948_5,w948_6,w948_7,w948_8]
private theorem cov948 : dfaShardWords suffix948 6 = bucket948 := by decide +kernel
theorem close948 (v : List Int) (hv : v ∈ dfaShardWords suffix948 6) : ClosedSkeleton12 v := by
  rw [cov948] at hv
  simp only [bucket948,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k948_0
  · exact hv.symm ▸ k948_1
  · exact hv.symm ▸ k948_2
  · exact hv.symm ▸ k948_3
  · exact hv.symm ▸ k948_4
  · exact hv.symm ▸ k948_5
  · exact hv.symm ▸ k948_6
  · exact hv.symm ▸ k948_7
  · exact hv.symm ▸ k948_8
#print axioms close948
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix949 : List Int := [1,-6,-1,6,6,6]
private def w949_0 : List Int := [6,1,1,1,1,1,1,-6,-1,6,6,6]
private theorem k949_0 : ClosedSkeleton12 w949_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w949_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_0 28 (by decide +kernel))
private def w949_1 : List Int := [-1,-6,1,-6,1,1,1,-6,-1,6,6,6]
private theorem k949_1 : ClosedSkeleton12 w949_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w949_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_1 28 (by decide +kernel))
private def w949_2 : List Int := [1,-6,-6,1,-6,1,1,-6,-1,6,6,6]
private theorem k949_2 : ClosedSkeleton12 w949_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w949_3 : List Int := [-1,-1,-1,6,-1,-6,1,-6,-1,6,6,6]
private theorem k949_3 : ClosedSkeleton12 w949_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w949_4 : List Int := [1,1,1,6,-1,-6,1,-6,-1,6,6,6]
private theorem k949_4 : ClosedSkeleton12 w949_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w949_5 : List Int := [6,-1,-6,-6,-6,-6,1,-6,-1,6,6,6]
private theorem k949_5 : ClosedSkeleton12 w949_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w949_6 : List Int := [-1,-1,-1,6,-1,6,1,-6,-1,6,6,6]
private theorem k949_6 : ClosedSkeleton12 w949_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w949_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w949_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w949_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w949_6 28 (by decide +kernel))
private def w949_7 : List Int := [1,1,1,6,-1,6,1,-6,-1,6,6,6]
private theorem k949_7 : ClosedSkeleton12 w949_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w949_8 : List Int := [6,-1,6,6,6,6,1,-6,-1,6,6,6]
private theorem k949_8 : ClosedSkeleton12 w949_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket949 : List (List Int) := [w949_0,w949_1,w949_2,w949_3,w949_4,w949_5,w949_6,w949_7,w949_8]
private theorem cov949 : dfaShardWords suffix949 6 = bucket949 := by decide +kernel
theorem close949 (v : List Int) (hv : v ∈ dfaShardWords suffix949 6) : ClosedSkeleton12 v := by
  rw [cov949] at hv
  simp only [bucket949,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k949_0
  · exact hv.symm ▸ k949_1
  · exact hv.symm ▸ k949_2
  · exact hv.symm ▸ k949_3
  · exact hv.symm ▸ k949_4
  · exact hv.symm ▸ k949_5
  · exact hv.symm ▸ k949_6
  · exact hv.symm ▸ k949_7
  · exact hv.symm ▸ k949_8
#print axioms close949
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix950 : List Int := [-6,-6,-1,6,6,6]
private def w950_0 : List Int := [1,1,6,6,-1,-1,-6,-6,-1,6,6,6]
private theorem k950_0 : ClosedSkeleton12 w950_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w950_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_0 28 (by decide +kernel))
private def w950_1 : List Int := [-6,1,6,-1,-6,-1,-6,-6,-1,6,6,6]
private theorem k950_1 : ClosedSkeleton12 w950_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_1 28 (by decide +kernel))
private def w950_2 : List Int := [-6,1,6,1,-6,-1,-6,-6,-1,6,6,6]
private theorem k950_2 : ClosedSkeleton12 w950_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w950_3 : List Int := [6,1,-6,-1,6,-1,-6,-6,-1,6,6,6]
private theorem k950_3 : ClosedSkeleton12 w950_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w950_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w950_3 28 (by decide +kernel))
private def w950_4 : List Int := [-1,-6,-6,-6,-6,1,-6,-6,-1,6,6,6]
private theorem k950_4 : ClosedSkeleton12 w950_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w950_5 : List Int := [1,-6,-1,6,-1,-6,-6,-6,-1,6,6,6]
private theorem k950_5 : ClosedSkeleton12 w950_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w950_6 : List Int := [1,-6,1,6,-1,-6,-6,-6,-1,6,6,6]
private theorem k950_6 : ClosedSkeleton12 w950_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w950_7 : List Int := [-6,-1,-6,-6,1,-6,-6,-6,-1,6,6,6]
private theorem k950_7 : ClosedSkeleton12 w950_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket950 : List (List Int) := [w950_0,w950_1,w950_2,w950_3,w950_4,w950_5,w950_6,w950_7]
private theorem cov950 : dfaShardWords suffix950 6 = bucket950 := by decide +kernel
theorem close950 (v : List Int) (hv : v ∈ dfaShardWords suffix950 6) : ClosedSkeleton12 v := by
  rw [cov950] at hv
  simp only [bucket950,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k950_0
  · exact hv.symm ▸ k950_1
  · exact hv.symm ▸ k950_2
  · exact hv.symm ▸ k950_3
  · exact hv.symm ▸ k950_4
  · exact hv.symm ▸ k950_5
  · exact hv.symm ▸ k950_6
  · exact hv.symm ▸ k950_7
#print axioms close950
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix951 : List Int := [-1,6,-1,6,6,6]
private def w951_0 : List Int := [-6,-1,-1,-1,-1,-1,-1,6,-1,6,6,6]
private theorem k951_0 : ClosedSkeleton12 w951_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_0 28 (by decide +kernel))
private def w951_1 : List Int := [-1,-1,-1,-1,-6,-1,-1,6,-1,6,6,6]
private theorem k951_1 : ClosedSkeleton12 w951_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_2 : List Int := [-6,1,6,-1,-1,-6,-1,6,-1,6,6,6]
private theorem k951_2 : ClosedSkeleton12 w951_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_3 : List Int := [6,6,1,6,-1,-6,-1,6,-1,6,6,6]
private theorem k951_3 : ClosedSkeleton12 w951_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_4 : List Int := [-6,1,6,1,1,-6,-1,6,-1,6,6,6]
private theorem k951_4 : ClosedSkeleton12 w951_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_5 : List Int := [6,6,1,6,1,-6,-1,6,-1,6,6,6]
private theorem k951_5 : ClosedSkeleton12 w951_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_6 : List Int := [-1,-6,-1,-6,-6,-6,-1,6,-1,6,6,6]
private theorem k951_6 : ClosedSkeleton12 w951_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w951_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w951_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w951_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w951_6 28 (by decide +kernel))
private def w951_7 : List Int := [-6,-6,1,-6,-1,6,-1,6,-1,6,6,6]
private theorem k951_7 : ClosedSkeleton12 w951_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_8 : List Int := [6,1,-6,1,1,6,-1,6,-1,6,6,6]
private theorem k951_8 : ClosedSkeleton12 w951_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w951_9 : List Int := [-1,-6,-1,6,6,6,-1,6,-1,6,6,6]
private theorem k951_9 : ClosedSkeleton12 w951_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket951 : List (List Int) := [w951_0,w951_1,w951_2,w951_3,w951_4,w951_5,w951_6,w951_7,w951_8,w951_9]
private theorem cov951 : dfaShardWords suffix951 6 = bucket951 := by decide +kernel
theorem close951 (v : List Int) (hv : v ∈ dfaShardWords suffix951 6) : ClosedSkeleton12 v := by
  rw [cov951] at hv
  simp only [bucket951,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k951_0
  · exact hv.symm ▸ k951_1
  · exact hv.symm ▸ k951_2
  · exact hv.symm ▸ k951_3
  · exact hv.symm ▸ k951_4
  · exact hv.symm ▸ k951_5
  · exact hv.symm ▸ k951_6
  · exact hv.symm ▸ k951_7
  · exact hv.symm ▸ k951_8
  · exact hv.symm ▸ k951_9
#print axioms close951
end AK3.Cost13.Batch
