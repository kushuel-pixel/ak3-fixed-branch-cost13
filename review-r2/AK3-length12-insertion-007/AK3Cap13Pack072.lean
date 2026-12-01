import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix291 : List Int := [1,1,-6,-6,1,1]
private def w291_0 : List Int := [6,-1,-1,-1,6,1,1,1,-6,-6,1,1]
private theorem k291_0 : ClosedSkeleton12 w291_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_1 : List Int := [6,1,1,1,6,1,1,1,-6,-6,1,1]
private theorem k291_1 : ClosedSkeleton12 w291_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w291_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w291_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w291_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_1 28 (by decide +kernel))
private def w291_2 : List Int := [-6,-1,-1,6,-1,-6,1,1,-6,-6,1,1]
private theorem k291_2 : ClosedSkeleton12 w291_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w291_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_2 28 (by decide +kernel))
private def w291_3 : List Int := [-6,-1,-1,6,1,-6,1,1,-6,-6,1,1]
private theorem k291_3 : ClosedSkeleton12 w291_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_4 : List Int := [6,1,-6,-1,-6,-6,1,1,-6,-6,1,1]
private theorem k291_4 : ClosedSkeleton12 w291_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_5 : List Int := [6,6,1,-6,-6,-6,1,1,-6,-6,1,1]
private theorem k291_5 : ClosedSkeleton12 w291_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_6 : List Int := [6,-1,-1,-6,-1,6,1,1,-6,-6,1,1]
private theorem k291_6 : ClosedSkeleton12 w291_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w291_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w291_6 28 (by decide +kernel))
private def w291_7 : List Int := [-6,1,6,-1,6,6,1,1,-6,-6,1,1]
private theorem k291_7 : ClosedSkeleton12 w291_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_8 : List Int := [-6,1,6,1,6,6,1,1,-6,-6,1,1]
private theorem k291_8 : ClosedSkeleton12 w291_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w291_9 : List Int := [6,6,1,6,6,6,1,1,-6,-6,1,1]
private theorem k291_9 : ClosedSkeleton12 w291_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket291 : List (List Int) := [w291_0,w291_1,w291_2,w291_3,w291_4,w291_5,w291_6,w291_7,w291_8,w291_9]
private theorem cov291 : dfaShardWords suffix291 6 = bucket291 := by decide +kernel
theorem close291 (v : List Int) (hv : v ∈ dfaShardWords suffix291 6) : ClosedSkeleton12 v := by
  rw [cov291] at hv
  simp only [bucket291,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k291_0
  · exact hv.symm ▸ k291_1
  · exact hv.symm ▸ k291_2
  · exact hv.symm ▸ k291_3
  · exact hv.symm ▸ k291_4
  · exact hv.symm ▸ k291_5
  · exact hv.symm ▸ k291_6
  · exact hv.symm ▸ k291_7
  · exact hv.symm ▸ k291_8
  · exact hv.symm ▸ k291_9
#print axioms close291
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix292 : List Int := [-6,1,-6,-6,1,1]
private def w292_0 : List Int := [1,-6,-1,6,-1,-1,-6,1,-6,-6,1,1]
private theorem k292_0 : ClosedSkeleton12 w292_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_1 : List Int := [1,-6,1,6,-1,-1,-6,1,-6,-6,1,1]
private theorem k292_1 : ClosedSkeleton12 w292_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_2 : List Int := [-1,6,6,1,6,-1,-6,1,-6,-6,1,1]
private theorem k292_2 : ClosedSkeleton12 w292_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_3 : List Int := [-1,-6,1,6,1,1,-6,1,-6,-6,1,1]
private theorem k292_3 : ClosedSkeleton12 w292_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w292_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w292_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w292_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_3 28 (by decide +kernel))
private def w292_4 : List Int := [-1,-1,-6,-6,-6,1,-6,1,-6,-6,1,1]
private theorem k292_4 : ClosedSkeleton12 w292_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_5 : List Int := [1,6,6,-1,6,1,-6,1,-6,-6,1,1]
private theorem k292_5 : ClosedSkeleton12 w292_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w292_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w292_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w292_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_5 28 (by decide +kernel))
private def w292_6 : List Int := [1,6,6,1,6,1,-6,1,-6,-6,1,1]
private theorem k292_6 : ClosedSkeleton12 w292_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_7 : List Int := [-1,-1,6,6,6,1,-6,1,-6,-6,1,1]
private theorem k292_7 : ClosedSkeleton12 w292_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w292_8 : List Int := [-1,6,-1,-1,-1,-6,-6,1,-6,-6,1,1]
private theorem k292_8 : ClosedSkeleton12 w292_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w292_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w292_8 28 (by decide +kernel))
private def w292_9 : List Int := [-1,6,1,1,1,-6,-6,1,-6,-6,1,1]
private theorem k292_9 : ClosedSkeleton12 w292_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket292 : List (List Int) := [w292_0,w292_1,w292_2,w292_3,w292_4,w292_5,w292_6,w292_7,w292_8,w292_9]
private theorem cov292 : dfaShardWords suffix292 6 = bucket292 := by decide +kernel
theorem close292 (v : List Int) (hv : v ∈ dfaShardWords suffix292 6) : ClosedSkeleton12 v := by
  rw [cov292] at hv
  simp only [bucket292,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k292_0
  · exact hv.symm ▸ k292_1
  · exact hv.symm ▸ k292_2
  · exact hv.symm ▸ k292_3
  · exact hv.symm ▸ k292_4
  · exact hv.symm ▸ k292_5
  · exact hv.symm ▸ k292_6
  · exact hv.symm ▸ k292_7
  · exact hv.symm ▸ k292_8
  · exact hv.symm ▸ k292_9
#print axioms close292
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix293 : List Int := [6,1,-6,-6,1,1]
private def w293_0 : List Int := [1,1,6,-1,-1,-1,6,1,-6,-6,1,1]
private theorem k293_0 : ClosedSkeleton12 w293_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_1 : List Int := [1,6,-1,-6,-1,-1,6,1,-6,-6,1,1]
private theorem k293_1 : ClosedSkeleton12 w293_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w293_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w293_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w293_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w293_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w293_1 28 (by decide +kernel))
private def w293_2 : List Int := [-1,-6,-6,1,-6,-1,6,1,-6,-6,1,1]
private theorem k293_2 : ClosedSkeleton12 w293_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_3 : List Int := [-1,-6,-6,1,6,-1,6,1,-6,-6,1,1]
private theorem k293_3 : ClosedSkeleton12 w293_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_4 : List Int := [1,1,6,1,1,1,6,1,-6,-6,1,1]
private theorem k293_4 : ClosedSkeleton12 w293_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_5 : List Int := [-1,6,1,-6,1,1,6,1,-6,-6,1,1]
private theorem k293_5 : ClosedSkeleton12 w293_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_6 : List Int := [-1,6,1,6,1,1,6,1,-6,-6,1,1]
private theorem k293_6 : ClosedSkeleton12 w293_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_7 : List Int := [1,-6,-6,-1,-6,1,6,1,-6,-6,1,1]
private theorem k293_7 : ClosedSkeleton12 w293_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w293_8 : List Int := [1,-6,-6,-6,1,6,6,1,-6,-6,1,1]
private theorem k293_8 : ClosedSkeleton12 w293_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w293_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w293_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w293_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w293_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w293_8 28 (by decide +kernel))
private def w293_9 : List Int := [1,6,6,6,1,6,6,1,-6,-6,1,1]
private theorem k293_9 : ClosedSkeleton12 w293_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket293 : List (List Int) := [w293_0,w293_1,w293_2,w293_3,w293_4,w293_5,w293_6,w293_7,w293_8,w293_9]
private theorem cov293 : dfaShardWords suffix293 6 = bucket293 := by decide +kernel
theorem close293 (v : List Int) (hv : v ∈ dfaShardWords suffix293 6) : ClosedSkeleton12 v := by
  rw [cov293] at hv
  simp only [bucket293,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k293_0
  · exact hv.symm ▸ k293_1
  · exact hv.symm ▸ k293_2
  · exact hv.symm ▸ k293_3
  · exact hv.symm ▸ k293_4
  · exact hv.symm ▸ k293_5
  · exact hv.symm ▸ k293_6
  · exact hv.symm ▸ k293_7
  · exact hv.symm ▸ k293_8
  · exact hv.symm ▸ k293_9
#print axioms close293
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix294 : List Int := [-1,-6,-6,-6,1,1]
private def w294_0 : List Int := [6,6,-1,-6,-6,-1,-1,-6,-6,-6,1,1]
private theorem k294_0 : ClosedSkeleton12 w294_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w294_1 : List Int := [6,1,-6,-6,-1,-6,-1,-6,-6,-6,1,1]
private theorem k294_1 : ClosedSkeleton12 w294_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w294_2 : List Int := [-1,6,-1,6,1,-6,-1,-6,-6,-6,1,1]
private theorem k294_2 : ClosedSkeleton12 w294_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w294_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w294_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w294_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w294_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w294_2 28 (by decide +kernel))
private def w294_3 : List Int := [1,6,6,-1,-6,-6,-1,-6,-6,-6,1,1]
private theorem k294_3 : ClosedSkeleton12 w294_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w294_4 : List Int := [1,6,6,1,-6,-6,-1,-6,-6,-6,1,1]
private theorem k294_4 : ClosedSkeleton12 w294_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w294_5 : List Int := [-1,-1,-6,-1,-1,6,-1,-6,-6,-6,1,1]
private theorem k294_5 : ClosedSkeleton12 w294_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w294_6 : List Int := [-1,-1,-6,1,1,6,-1,-6,-6,-6,1,1]
private theorem k294_6 : ClosedSkeleton12 w294_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket294 : List (List Int) := [w294_0,w294_1,w294_2,w294_3,w294_4,w294_5,w294_6]
private theorem cov294 : dfaShardWords suffix294 6 = bucket294 := by decide +kernel
theorem close294 (v : List Int) (hv : v ∈ dfaShardWords suffix294 6) : ClosedSkeleton12 v := by
  rw [cov294] at hv
  simp only [bucket294,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k294_0
  · exact hv.symm ▸ k294_1
  · exact hv.symm ▸ k294_2
  · exact hv.symm ▸ k294_3
  · exact hv.symm ▸ k294_4
  · exact hv.symm ▸ k294_5
  · exact hv.symm ▸ k294_6
#print axioms close294
end AK3.Cost13.Batch
