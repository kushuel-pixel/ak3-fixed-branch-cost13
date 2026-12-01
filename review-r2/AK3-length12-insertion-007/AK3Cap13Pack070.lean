import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix283 : List Int := [1,-6,1,-6,1,1]
private def w283_0 : List Int := [6,-1,-6,-6,1,1,1,-6,1,-6,1,1]
private theorem k283_0 : ClosedSkeleton12 w283_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w283_1 : List Int := [6,-1,6,6,1,1,1,-6,1,-6,1,1]
private theorem k283_1 : ClosedSkeleton12 w283_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w283_2 : List Int := [-1,6,6,1,-6,1,1,-6,1,-6,1,1]
private theorem k283_2 : ClosedSkeleton12 w283_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w283_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w283_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_2 28 (by decide +kernel))
private def w283_3 : List Int := [-6,-6,-6,-6,-6,1,1,-6,1,-6,1,1]
private theorem k283_3 : ClosedSkeleton12 w283_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w283_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w283_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w283_3 28 (by decide +kernel))
private def w283_4 : List Int := [-6,1,-6,-1,-1,6,1,-6,1,-6,1,1]
private theorem k283_4 : ClosedSkeleton12 w283_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w283_5 : List Int := [6,6,1,-6,1,6,1,-6,1,-6,1,1]
private theorem k283_5 : ClosedSkeleton12 w283_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w283_6 : List Int := [-1,-1,6,1,6,6,1,-6,1,-6,1,1]
private theorem k283_6 : ClosedSkeleton12 w283_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket283 : List (List Int) := [w283_0,w283_1,w283_2,w283_3,w283_4,w283_5,w283_6]
private theorem cov283 : dfaShardWords suffix283 6 = bucket283 := by decide +kernel
theorem close283 (v : List Int) (hv : v ∈ dfaShardWords suffix283 6) : ClosedSkeleton12 v := by
  rw [cov283] at hv
  simp only [bucket283,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k283_0
  · exact hv.symm ▸ k283_1
  · exact hv.symm ▸ k283_2
  · exact hv.symm ▸ k283_3
  · exact hv.symm ▸ k283_4
  · exact hv.symm ▸ k283_5
  · exact hv.symm ▸ k283_6
#print axioms close283
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix284 : List Int := [-6,-6,1,-6,1,1]
private def w284_0 : List Int := [-6,-6,-1,-1,-1,-1,-6,-6,1,-6,1,1]
private theorem k284_0 : ClosedSkeleton12 w284_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_1 : List Int := [-1,-6,-1,-1,-6,-1,-6,-6,1,-6,1,1]
private theorem k284_1 : ClosedSkeleton12 w284_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w284_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w284_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w284_1 28 (by decide +kernel))
private def w284_2 : List Int := [-1,-1,-1,-6,-6,-1,-6,-6,1,-6,1,1]
private theorem k284_2 : ClosedSkeleton12 w284_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_3 : List Int := [1,1,1,-6,-6,-1,-6,-6,1,-6,1,1]
private theorem k284_3 : ClosedSkeleton12 w284_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_4 : List Int := [-6,-1,6,1,6,-1,-6,-6,1,-6,1,1]
private theorem k284_4 : ClosedSkeleton12 w284_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_5 : List Int := [6,6,6,6,1,1,-6,-6,1,-6,1,1]
private theorem k284_5 : ClosedSkeleton12 w284_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_6 : List Int := [1,6,-1,-1,-6,1,-6,-6,1,-6,1,1]
private theorem k284_6 : ClosedSkeleton12 w284_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_7 : List Int := [-6,1,-6,1,6,1,-6,-6,1,-6,1,1]
private theorem k284_7 : ClosedSkeleton12 w284_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_8 : List Int := [6,-1,-1,-1,-1,-6,-6,-6,1,-6,1,1]
private theorem k284_8 : ClosedSkeleton12 w284_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_9 : List Int := [-1,-6,1,-6,-1,-6,-6,-6,1,-6,1,1]
private theorem k284_9 : ClosedSkeleton12 w284_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_10 : List Int := [1,6,1,-6,1,-6,-6,-6,1,-6,1,1]
private theorem k284_10 : ClosedSkeleton12 w284_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w284_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w284_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w284_10 28 (by decide +kernel))
private def w284_11 : List Int := [-6,-6,1,1,-6,-6,-6,-6,1,-6,1,1]
private theorem k284_11 : ClosedSkeleton12 w284_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w284_12 : List Int := [6,1,1,-6,-6,-6,-6,-6,1,-6,1,1]
private theorem k284_12 : ClosedSkeleton12 w284_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w284_12 28 (by decide +kernel))
def bucket284 : List (List Int) := [w284_0,w284_1,w284_2,w284_3,w284_4,w284_5,w284_6,w284_7,w284_8,w284_9,w284_10,w284_11,w284_12]
private theorem cov284 : dfaShardWords suffix284 6 = bucket284 := by decide +kernel
theorem close284 (v : List Int) (hv : v ∈ dfaShardWords suffix284 6) : ClosedSkeleton12 v := by
  rw [cov284] at hv
  simp only [bucket284,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k284_0
  · exact hv.symm ▸ k284_1
  · exact hv.symm ▸ k284_2
  · exact hv.symm ▸ k284_3
  · exact hv.symm ▸ k284_4
  · exact hv.symm ▸ k284_5
  · exact hv.symm ▸ k284_6
  · exact hv.symm ▸ k284_7
  · exact hv.symm ▸ k284_8
  · exact hv.symm ▸ k284_9
  · exact hv.symm ▸ k284_10
  · exact hv.symm ▸ k284_11
  · exact hv.symm ▸ k284_12
#print axioms close284
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix285 : List Int := [-1,6,1,-6,1,1]
private def w285_0 : List Int := [6,-1,-6,-6,-1,-1,-1,6,1,-6,1,1]
private theorem k285_0 : ClosedSkeleton12 w285_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_0 28 (by decide +kernel))
private def w285_1 : List Int := [6,-1,6,6,-1,-1,-1,6,1,-6,1,1]
private theorem k285_1 : ClosedSkeleton12 w285_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w285_2 : List Int := [1,-6,-6,1,-6,-1,-1,6,1,-6,1,1]
private theorem k285_2 : ClosedSkeleton12 w285_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w285_3 : List Int := [-6,-1,6,-1,-1,6,-1,6,1,-6,1,1]
private theorem k285_3 : ClosedSkeleton12 w285_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_3 28 (by decide +kernel))
private def w285_4 : List Int := [1,-6,-6,-6,-1,6,-1,6,1,-6,1,1]
private theorem k285_4 : ClosedSkeleton12 w285_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w285_5 : List Int := [1,6,6,6,-1,6,-1,6,1,-6,1,1]
private theorem k285_5 : ClosedSkeleton12 w285_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_5 28 (by decide +kernel))
private def w285_6 : List Int := [-1,-6,-6,-6,1,6,-1,6,1,-6,1,1]
private theorem k285_6 : ClosedSkeleton12 w285_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_6 28 (by decide +kernel))
private def w285_7 : List Int := [6,6,-1,6,1,6,-1,6,1,-6,1,1]
private theorem k285_7 : ClosedSkeleton12 w285_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_7 28 (by decide +kernel))
private def w285_8 : List Int := [-1,6,6,6,1,6,-1,6,1,-6,1,1]
private theorem k285_8 : ClosedSkeleton12 w285_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w285_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w285_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w285_8 28 (by decide +kernel))
private def w285_9 : List Int := [-6,-1,-1,-1,6,6,-1,6,1,-6,1,1]
private theorem k285_9 : ClosedSkeleton12 w285_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w285_10 : List Int := [-6,1,1,1,6,6,-1,6,1,-6,1,1]
private theorem k285_10 : ClosedSkeleton12 w285_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w285_11 : List Int := [1,1,-6,1,6,6,-1,6,1,-6,1,1]
private theorem k285_11 : ClosedSkeleton12 w285_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket285 : List (List Int) := [w285_0,w285_1,w285_2,w285_3,w285_4,w285_5,w285_6,w285_7,w285_8,w285_9,w285_10,w285_11]
private theorem cov285 : dfaShardWords suffix285 6 = bucket285 := by decide +kernel
theorem close285 (v : List Int) (hv : v ∈ dfaShardWords suffix285 6) : ClosedSkeleton12 v := by
  rw [cov285] at hv
  simp only [bucket285,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k285_0
  · exact hv.symm ▸ k285_1
  · exact hv.symm ▸ k285_2
  · exact hv.symm ▸ k285_3
  · exact hv.symm ▸ k285_4
  · exact hv.symm ▸ k285_5
  · exact hv.symm ▸ k285_6
  · exact hv.symm ▸ k285_7
  · exact hv.symm ▸ k285_8
  · exact hv.symm ▸ k285_9
  · exact hv.symm ▸ k285_10
  · exact hv.symm ▸ k285_11
#print axioms close285
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix286 : List Int := [1,6,1,-6,1,1]
private def w286_0 : List Int := [6,-1,-6,-6,1,1,1,6,1,-6,1,1]
private theorem k286_0 : ClosedSkeleton12 w286_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w286_1 : List Int := [6,-1,6,6,1,1,1,6,1,-6,1,1]
private theorem k286_1 : ClosedSkeleton12 w286_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w286_2 : List Int := [-1,6,6,1,-6,1,1,6,1,-6,1,1]
private theorem k286_2 : ClosedSkeleton12 w286_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w286_3 : List Int := [-6,-6,-6,-6,-6,1,1,6,1,-6,1,1]
private theorem k286_3 : ClosedSkeleton12 w286_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w286_4 : List Int := [-6,1,-6,-1,-1,6,1,6,1,-6,1,1]
private theorem k286_4 : ClosedSkeleton12 w286_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w286_5 : List Int := [6,6,1,-6,1,6,1,6,1,-6,1,1]
private theorem k286_5 : ClosedSkeleton12 w286_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w286_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w286_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w286_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w286_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w286_5 28 (by decide +kernel))
private def w286_6 : List Int := [-1,-1,6,1,6,6,1,6,1,-6,1,1]
private theorem k286_6 : ClosedSkeleton12 w286_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket286 : List (List Int) := [w286_0,w286_1,w286_2,w286_3,w286_4,w286_5,w286_6]
private theorem cov286 : dfaShardWords suffix286 6 = bucket286 := by decide +kernel
theorem close286 (v : List Int) (hv : v ∈ dfaShardWords suffix286 6) : ClosedSkeleton12 v := by
  rw [cov286] at hv
  simp only [bucket286,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k286_0
  · exact hv.symm ▸ k286_1
  · exact hv.symm ▸ k286_2
  · exact hv.symm ▸ k286_3
  · exact hv.symm ▸ k286_4
  · exact hv.symm ▸ k286_5
  · exact hv.symm ▸ k286_6
#print axioms close286
end AK3.Cost13.Batch
